/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.SplitTorus
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import TauCeti.Topology.Algebra.Group.CompactElements
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SeparablyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Coalgebra.GroupLike.DiscreteValuationRing
import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# Reductive models of tori

Let `O` be a discrete valuation ring with fraction field `K`, and `T` a torus over `K`. This file
shows that `T` has at most one reductive model over `O`, up to unique isomorphism, and hence at most
one hyperspecial subgroup, and it describes the integral points of that model inside `T(K)`.

The main point is that a reductive model `𝒢` of `T` becomes diagonalizable after a finite extension
of discrete valuation rings whose field splits `T`: its coordinate algebra is then spanned by
group-like elements. Indeed `𝒢` is commutative, since `T` is and `O[𝒢]` is torsion-free. So its
special fiber is a commutative connected reductive group, that is, a torus. A flat Hopf algebra of
finite type over a discrete valuation ring whose generic and geometric special fibers are spanned by
group-like elements is itself spanned by them, provided that it is a domain. Homomorphisms to a
diagonalizable group are given by characters, and characters of the generic fiber of a smooth model
are integral. So homomorphisms from smooth models to `𝒢` can be constructed on the generic fiber,
first over the extension, and then over `O` by faithfully flat descent.

## Main results

Here `𝒢` is a reductive model of the torus `T`.

* `TauCeti.IntegralModel.SmoothModel.IsReductive.torus_specialFiber`: the special fiber of `𝒢` is
  a torus.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.groupLikeSetSpan_localRing_eq_top`: `𝒢` is
  diagonalizable over every finite extension of discrete valuation rings that splits `T`.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.existsUnique_extend`: a homomorphism `G → T` over
  `K` extends uniquely to every smooth model of `G`, with values in `𝒢`.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.nonempty_iso`: two reductive models of `T` are
  isomorphic, by a unique isomorphism.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.mem_integralPoints_iff_forall_pow`: a point of
  `T(K)` is integral exactly when its powers have bounded denominators.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.isGreatest_integralPoints`: over a nonarchimedean
  local field, the integral points of `𝒢` are the greatest compact subgroup of `T(K)`.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.integralPoints_eq_compactElements`: they are the
  compact elements of `T(K)`, which define unramified characters.
* `TauCeti.IntegralModel.IsHyperspecialSubgroup.eq_of_torus`: `T` has at most one hyperspecial
  subgroup.
* `TauCeti.IntegralModel.isHyperspecialSubgroup_splitTorus_iff`: the hyperspecial subgroup of the
  split torus is the group of points with coordinates in `Oˣ`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  4.6.31, pp. 136–137.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.8.1.
* B. Conrad, *Reductive group schemes* (2014).
-/

public section

open CategoryTheory IsLocalRing TensorProduct
open scoped nonZeroDivisors

namespace TauCeti.IntegralModel

universe u

namespace SmoothModel

/-- A smooth model of a commutative group is commutative, when `O → K` is injective. -/
theorem isCocomm_coord {O K : Type u} [CommRing O] [CommRing K] [Algebra O K] [FaithfulSMul O K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)
    [hH : _root_.Coalgebra.IsCocomm K H] : _root_.Coalgebra.IsCocomm O 𝒢.coord := by
  let i := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)
  have : _root_.Coalgebra.IsCocomm K (K ⊗[O] 𝒢.coord) :=
    Coalgebra.IsCocomm.of_surjective (hA := hH) i.symm i.symm.surjective
  exact Coalgebra.IsCocomm.of_baseChange_of_flat K

/-- The special fiber of a reductive model of a commutative group is a torus. -/
theorem IsReductive.torus_specialFiber {O K : Type u} [CommRing O] [IsLocalRing O] [Field K]
    [Algebra O K] [FaithfulSMul O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    {𝒢 : SmoothModel O K H} [_root_.Coalgebra.IsCocomm K H] (h𝒢 : 𝒢.IsReductive) :
    torusCommHopfAlgProperty (ResidueField O) 𝒢.specialFiber := by
  have := 𝒢.isCocomm_coord
  have : _root_.Coalgebra.IsCocomm (ResidueField O) 𝒢.specialFiber.obj :=
    inferInstanceAs (_root_.Coalgebra.IsCocomm (ResidueField O) (ResidueField O ⊗[O] 𝒢.coord))
  exact h𝒢.specialFiber.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm _ _)

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {T : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- **Reductive models of a torus split over an extension of discrete valuation rings.** Let `𝒢` be
a reductive model over `O` of a torus `T`, and `E` a finite extension of discrete valuation rings
whose field splits `T`. Then `𝒢` is diagonalizable over `E.localRing`. -/
theorem IsReductive.groupLikeSetSpan_localRing_eq_top {𝒢 : SmoothModel O K T}
    (h𝒢 : 𝒢.IsReductive) (E : FiniteDVRExtension O K)
    (hE : splitTorusCommHopfAlgProperty E.extensionField
      (FiniteTypeCommHopfAlgCat.baseChange (K := E.extensionField) T)) :
    Subcoalgebra.groupLikeSetSpan (R := E.localRing) (C := E.localRing ⊗[O] 𝒢.coord)
      Set.univ = ⊤ := by
  let O' := E.localRing
  let L := E.extensionField
  have : _root_.Coalgebra.IsCocomm L (L ⊗[K] T) := hE.torus.isCocomm _ _
  have : _root_.Coalgebra.IsCocomm K T := Coalgebra.IsCocomm.of_baseChange (K := L)
  let F := AlgebraicClosure (ResidueField O')
  have : Module.Flat O 𝒢.coord := inferInstance
  let i := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)
  let eK : L ⊗[K] T ≃ₐc[L] L ⊗[O'] (O' ⊗[O] 𝒢.coord) :=
    (i.symm.baseChange L).trans <|
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O K 𝒢.coord L).trans
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O O' 𝒢.coord L).symm
  let eF : F ⊗[ResidueField O] (ResidueField O ⊗[O] 𝒢.coord) ≃ₐc[F] F ⊗[O'] (O' ⊗[O] 𝒢.coord) :=
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O (ResidueField O) 𝒢.coord F).trans
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O O' 𝒢.coord F).symm
  have : IsLocalHom (algebraMap O' F) := by
    rw [IsScalarTower.algebraMap_eq O' (ResidueField O') F, ResidueField.algebraMap_eq]
    exact RingHom.isLocalHom_comp _ _
  have hK := (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv eK.toCoalgEquiv).1
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff L _).1 hE.groupLikeSpanned)
  have hF := (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv eF.toCoalgEquiv).1
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff F _).1 <|
      multiplicativeTypeCommHopfAlgProperty_iff_groupLikeSpannedProperty.1 <|
        (h𝒢.torus_specialFiber.baseChange F).multiplicativeType)
  have : IsDomain (O' ⊗[O] 𝒢.coord) := by
    obtain ⟨n, ⟨j⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).1 hE
    let e := (CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso j)).symm
    have : IsDomain (L ⊗[K] T) := e.toMulEquiv.isDomain (DiagonalizableGroup.coordinateRing L
      (SplitTorus.characterGroup (ULift.{u} (Fin n))))
    have : IsDomain (L ⊗[O'] (O' ⊗[O] 𝒢.coord)) := eK.symm.toMulEquiv.isDomain _
    exact (Algebra.TensorProduct.includeRight_injective (R := O') (A := L)
      (B := O' ⊗[O] 𝒢.coord) (FaithfulSMul.algebraMap_injective O' L)).isDomain
        (Algebra.TensorProduct.includeRight (R := O') (A := L)).toRingHom
  have : IsNoetherianRing (O' ⊗[O] 𝒢.coord) := Algebra.FiniteType.isNoetherianRing O' _
  have : IsHausdorff (maximalIdeal O') (O' ⊗[O] 𝒢.coord) := by
    rw [← IsHausdorff.map_algebraMap_iff (S := O' ⊗[O] 𝒢.coord)]
    refine IsHausdorff.of_isDomain _ fun h ↦ (maximalIdeal.isMaximal O').ne_top <| ?_
    -- The counit carries the ideal generated by the maximal ideal into the maximal ideal.
    have hle : (maximalIdeal O').map (algebraMap O' (O' ⊗[O] 𝒢.coord)) ≤
        (maximalIdeal O').comap (Bialgebra.counitAlgHom O' (O' ⊗[O] 𝒢.coord)) :=
      Ideal.map_le_iff_le_comap.2 fun r hr ↦ by simpa using hr
    have h1 := hle (h ▸ Submodule.mem_top (x := 1))
    rwa [Ideal.mem_comap, map_one, ← Ideal.eq_top_iff_one] at h1
  exact Subcoalgebra.groupLikeSetSpan_eq_top_of_baseChange hK hF

/-- Every torus is split by a finite extension of discrete valuation rings. -/
private theorem exists_finiteDVRExtension_split (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O K] [IsFractionRing O K]
    (hT : torusCommHopfAlgProperty K T) :
    ∃ E : FiniteDVRExtension O K, splitTorusCommHopfAlgProperty E.extensionField
      (FiniteTypeCommHopfAlgCat.baseChange (K := E.extensionField) T) := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  obtain ⟨E, ⟨e⟩⟩ := FiniteDVRExtension.exists_algEquiv_extensionField O K L
  let : Algebra L E.extensionField := e.symm.toRingHom.toAlgebra
  have : IsScalarTower K L E.extensionField :=
    .of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  exact ⟨E, (splitTorusCommHopfAlgProperty E.extensionField).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso K E.extensionField T)
    (hL.baseChange E.extensionField)⟩

/-- **Homomorphisms to a torus are integral.** Let `𝒢` be a reductive model over `O` of a torus,
and `A` a flat bialgebra over `O`. Every homomorphism `K ⊗[O] O[𝒢] → K ⊗[O] A` of bialgebras
carries `O[𝒢]` into `A`. -/
theorem IsReductive.exists_one_tmul_eq_apply_one_tmul (hT : torusCommHopfAlgProperty K T)
    {𝒢 : SmoothModel O K T} (h𝒢 : 𝒢.IsReductive) {A : Type*} [CommRing A] [Bialgebra O A]
    [Module.Flat O A] (φ : K ⊗[O] 𝒢.coord →ₐc[K] K ⊗[O] A) (a : 𝒢.coord) :
    ∃ b : A, 1 ⊗ₜ[O] b = φ (1 ⊗ₜ[O] a) := by
  obtain ⟨E, hE⟩ := exists_finiteDVRExtension_split O hT
  have hspan := h𝒢.groupLikeSetSpan_localRing_eq_top E hE
  have : Module.FaithfullyFlat O E.localRing := .of_flat_of_isLocalHom
  let L := E.extensionField
  -- `φL` is the base change of `φ` to `L`, on the algebras already extended to `E.localRing`.
  let φL : L ⊗[E.localRing] (E.localRing ⊗[O] 𝒢.coord) →ₐc[L]
      L ⊗[E.localRing] (E.localRing ⊗[O] A) :=
    (((Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O K A L).trans
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O E.localRing A L).symm).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)).comp
          ((Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O E.localRing 𝒢.coord L).trans
            (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O K 𝒢.coord L).symm).toBialgHom
  obtain ⟨c, hc⟩ := Subcoalgebra.exists_one_tmul_eq_apply_one_tmul hspan φL (1 ⊗ₜ[O] a)
  refine Module.FaithfullyFlat.exists_one_tmul_eq_of_rTensor_eq (S := E.localRing) (L := L) O⁰
    (y := c) ?_
  -- Both restrictions of scalars are the tower comparison on tensors `1 ⊗ y`.
  have hr (S : Type u) [CommRing S] [Algebra O S] [Algebra S L] [IsScalarTower O S L]
      (y : S ⊗[O] A) :
      (IsScalarTower.toAlgHom O S L).toLinearMap.rTensor A y =
        Bialgebra.TensorProduct.baseChangeTowerBialgEquiv O S A L (1 ⊗ₜ y) := by
    induction y with
    | tmul s x => simp [Algebra.smul_def]
    | add y z hy hz => rw [map_add, hy, hz, tmul_add, map_add]
  rw [hr, hr, hc]
  simp [φL]

section Extend

variable {𝒢 : SmoothModel O K T} {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- **Homomorphisms to a torus extend to smooth models.** Let `𝒢` be a reductive model over `O` of
a torus `T`, and `𝒢'` a smooth model over `O` of any affine group `G`. Every homomorphism
`φ : G → T` extends, uniquely, to a homomorphism `𝒢' → 𝒢` over `O`. -/
theorem IsReductive.existsUnique_extend (hT : torusCommHopfAlgProperty K T) (h𝒢 : 𝒢.IsReductive)
    (𝒢' : SmoothModel O K H) (φ : T ⟶ H) :
    ∃! F : 𝒢.coord ⟶ 𝒢'.coord, FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F ≫
      𝒢'.genericFiberIso.hom = 𝒢.genericFiberIso.hom ≫ φ := by
  have hK := FaithfulSMul.algebraMap_injective O K
  let f := 𝒢.genericFiberIso.hom ≫ φ ≫ 𝒢'.genericFiberIso.inv
  have hf (F : 𝒢.coord ⟶ 𝒢'.coord) : FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F ≫
      𝒢'.genericFiberIso.hom = 𝒢.genericFiberIso.hom ≫ φ ↔
        ∀ a, 1 ⊗ₜ[O] FiniteTypeCommHopfAlgCat.toBialgHom F a =
          FiniteTypeCommHopfAlgCat.toBialgHom f (1 ⊗ₜ[O] a) := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
    · rw [← FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul (K := K), h]
    · refine FiniteTypeCommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
        Algebra.TensorProduct.ext (by ext) <| AlgHom.ext fun a ↦
          (FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul (K := K) F 1 a).trans (h a)
  obtain ⟨F, hF, huniq⟩ := BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top hK
    (s := Set.univ) (Algebra.adjoin_univ O _) (FiniteTypeCommHopfAlgCat.toBialgHom f)
    fun a _ ↦ (h𝒢.exists_one_tmul_eq_apply_one_tmul hT _ a).imp fun _ ↦ Eq.symm
  simp only [hf]
  refine ⟨ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom F), fun a ↦ (hF a).symm,
    fun F' hF' ↦ ?_⟩
  exact FiniteTypeCommHopfAlgCat.hom_ext (huniq _ fun a ↦ (hF' a).symm)

/-- A homomorphism `φ : G → T` to a torus carries the integral points of any smooth model of `G` to
integral points of a reductive model of `T`. -/
theorem IsReductive.mapDomain_mem_integralPoints (hT : torusCommHopfAlgProperty K T)
    (h𝒢 : 𝒢.IsReductive) {𝒢' : SmoothModel O K H} (φ : T ⟶ H) {g : WithConv (H →ₐ[K] K)}
    (hg : g ∈ 𝒢'.integralPoints) :
    BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom φ) g ∈ 𝒢.integralPoints := by
  rw [mem_integralPoints_iff] at hg ⊢
  intro a
  obtain ⟨b, hb⟩ := h𝒢.exists_one_tmul_eq_apply_one_tmul hT (FiniteTypeCommHopfAlgCat.toBialgHom
    (𝒢.genericFiberIso.hom ≫ φ ≫ 𝒢'.genericFiberIso.inv)) a
  have h : FiniteTypeCommHopfAlgCat.toBialgHom 𝒢'.genericFiberIso.hom (1 ⊗ₜ[O] b) =
      FiniteTypeCommHopfAlgCat.toBialgHom φ
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) := by
    simp only [hb, FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply]
    exact FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢'.genericFiberIso _
  rw [BialgHom.mapDomain_apply_apply, ← h]
  exact hg b

/-- **A reductive model of a torus is terminal among its smooth models**: every smooth model of the
torus maps to it. The morphism is unique by `SmoothModel.Hom.instSubsingleton`. -/
theorem IsReductive.nonempty_hom (hT : torusCommHopfAlgProperty K T) (h𝒢 : 𝒢.IsReductive)
    (𝒢' : SmoothModel O K T) : Nonempty (Hom 𝒢 𝒢') := by
  obtain ⟨F, hF, -⟩ := h𝒢.existsUnique_extend hT 𝒢' (𝟙 T)
  exact ⟨CostructuredArrow.homMk F (by simpa using hF)⟩

/-- **A torus has at most one reductive model**, up to isomorphism of models. The isomorphism is
unique by `SmoothModel.Hom.instSubsingleton`. -/
theorem IsReductive.nonempty_iso (hT : torusCommHopfAlgProperty K T) (h𝒢 : 𝒢.IsReductive)
    {𝒢' : SmoothModel O K T} (h𝒢' : 𝒢'.IsReductive) :
    Nonempty (𝒢.toCostructuredArrow ≅ 𝒢'.toCostructuredArrow) := by
  obtain ⟨f⟩ := h𝒢.nonempty_hom hT 𝒢'
  obtain ⟨f'⟩ := h𝒢'.nonempty_hom hT 𝒢
  exact ⟨⟨f, f', Subsingleton.elim (α := Hom 𝒢 𝒢) _ _, Subsingleton.elim (α := Hom 𝒢' 𝒢') _ _⟩⟩

/-- The integral points of a reductive model of a torus contain those of every smooth model. -/
theorem IsReductive.integralPoints_le (hT : torusCommHopfAlgProperty K T) (h𝒢 : 𝒢.IsReductive)
    (𝒢' : SmoothModel O K T) : 𝒢'.integralPoints ≤ 𝒢.integralPoints := by
  obtain ⟨f⟩ := h𝒢.nonempty_hom hT 𝒢'
  exact Hom.integralPoints_le f

end Extend

/-- Let `C` be a Hopf algebra over a noetherian integrally closed domain `R`, spanned by group-like
elements, and `g` a point of `Spec C` over the fraction field `L` of `R`. If every coordinate
function has bounded denominators on the powers of `g`, then the value of every character at `g` is
almost integral, hence integral, and `g` is an integral point. -/
private theorem apply_mem_range_of_forall_pow {R L C : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field L] [Algebra R L] [IsFractionRing R L]
    [CommRing C] [HopfAlgebra R C]
    (hC : Subcoalgebra.groupLikeSetSpan (R := R) (C := C) Set.univ = ⊤) {g : WithConv (C →ₐ[R] L)}
    (hg : ∀ x : C, ∃ d : R, d ≠ 0 ∧ ∀ n : ℕ, d • (g ^ n) x ∈ (algebraMap R L).range) (x : C) :
    g x ∈ (algebraMap R L).range := by
  have hx : x ∈ Submodule.span R (Set.range (GroupLike.val (R := R))) :=
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 hC) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨χ, rfl⟩ := h
    obtain ⟨d, hd, h⟩ := hg χ.val
    have hpow (n : ℕ) : (g ^ n) χ.val = g χ.val ^ n := by
      rw [← GroupLike.val_characterValue, map_pow, Units.val_pow_eq_pow_val,
        GroupLike.val_characterValue]
    have : IsAlmostIntegral R (g χ.val) :=
      ⟨d, mem_nonZeroDivisors_of_ne_zero hd, fun n ↦ by simpa only [← hpow] using h n⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 this.isIntegral
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul s x _ hx =>
    rw [map_smul, Algebra.smul_def]
    exact mul_mem ⟨s, rfl⟩ hx

/-- Let `𝒢` be a smooth model that becomes diagonalizable over `E.localRing`. A point of its generic
fiber on whose powers every coordinate function has bounded denominators is an integral point: this
holds after extension to `E.localRing`, which is faithfully flat over `O`. -/
private theorem mem_integralPoints_of_forall_pow (𝒢 : SmoothModel O K T)
    (E : FiniteDVRExtension O K)
    (hspan : Subcoalgebra.groupLikeSetSpan (R := E.localRing) (C := E.localRing ⊗[O] 𝒢.coord)
      Set.univ = ⊤) {g : WithConv (T →ₐ[K] K)}
    (hg : ∀ h : T, ∃ d : O, d ≠ 0 ∧ ∀ n : ℕ, d • (g ^ n) h ∈ (algebraMap O K).range) :
    g ∈ 𝒢.integralPoints := by
  -- `Ψ g` is the point `s ⊗ a ↦ s g(a)` of `𝒢` with values in the extension field.
  let Ψ : WithConv (T →ₐ[K] K) →*
      WithConv (E.localRing ⊗[O] 𝒢.coord →ₐ[E.localRing] E.extensionField) :=
    AlgHom.baseChangePointsMulEquiv.toMonoidHom.comp <|
      (AlgHom.mapValue (IsScalarTower.toAlgHom O K E.extensionField)).comp <|
        (AlgHom.baseChangePointsMulEquiv (K := K)).symm.toMonoidHom.comp <|
          BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom)
  have hΨ (g : WithConv (T →ₐ[K] K)) (s : E.localRing) (a : 𝒢.coord) : Ψ g (s ⊗ₜ a) =
      s • algebraMap K E.extensionField
        (g (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a))) := by
    simp [Ψ]
  have hbdd (x : E.localRing ⊗[O] 𝒢.coord) : ∃ d : O, d ≠ 0 ∧
      ∀ n : ℕ, d • Ψ (g ^ n) x ∈ (IsScalarTower.toAlgHom O E.localRing E.extensionField).range := by
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      obtain ⟨d, hd, h⟩ :=
        hg (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a))
      refine ⟨d, hd, fun n ↦ ?_⟩
      obtain ⟨y, hy⟩ := h n
      refine (AlgHom.mem_range _).2 ⟨s * algebraMap O E.localRing y, ?_⟩
      rw [hΨ, map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply O K E.extensionField, hy,
        smul_comm, IsScalarTower.coe_toAlgHom', ← Algebra.smul_def,
        ← IsScalarTower.coe_toAlgHom' O K E.extensionField, map_smul]
    | add x y hx hy =>
      obtain ⟨d, hd, h⟩ := hx
      obtain ⟨d', hd', h'⟩ := hy
      refine ⟨d * d', mul_ne_zero hd hd', fun n ↦ ?_⟩
      rw [map_add, smul_add, mul_smul d d' (Ψ (g ^ n) y), mul_comm, mul_smul]
      exact add_mem (Subalgebra.smul_mem _ (h n) d') (Subalgebra.smul_mem _ (h' n) d)
  have : Module.FaithfullyFlat O E.localRing := .of_flat_of_isLocalHom
  refine (𝒢.mem_integralPoints_iff g).2 fun a ↦ ?_
  rw [← Module.FaithfullyFlat.algebraMap_mem_range_algebraMap_iff O⁰
    (S := E.localRing) (L := E.extensionField)]
  simpa [hΨ] using apply_mem_range_of_forall_pow (L := E.extensionField) hspan (g := Ψ g)
    (fun x ↦ by
      obtain ⟨d, hd, h⟩ := hbdd x
      refine ⟨algebraMap O E.localRing d, by simpa using hd, fun n ↦ ?_⟩
      obtain ⟨y, hy⟩ := h n
      exact ⟨y, by rw [algebraMap_smul, ← map_pow]; exact hy⟩) (1 ⊗ₜ a)

/-- **Integral points of a reductive model of a torus are the points with bounded powers.** Let `𝒢`
be a reductive model over `O` of a torus `T`. A point `g` of `T` is integral exactly when, for every
coordinate function `h` of `T`, the values `h(gⁿ)`, `n ≥ 0`, have a common denominator in `O`. -/
theorem IsReductive.mem_integralPoints_iff_forall_pow (hT : torusCommHopfAlgProperty K T)
    {𝒢 : SmoothModel O K T} (h𝒢 : 𝒢.IsReductive) {g : WithConv (T →ₐ[K] K)} :
    g ∈ 𝒢.integralPoints ↔
      ∀ h : T, ∃ d : O, d ≠ 0 ∧ ∀ n : ℕ, d • (g ^ n) h ∈ (algebraMap O K).range := by
  refine ⟨fun hg h ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨d, hd, hdh⟩ := 𝒢.exists_forall_smul_apply_mem_range h
    exact ⟨d, nonZeroDivisors.ne_zero hd, fun n ↦ hdh _ (pow_mem hg n)⟩
  · obtain ⟨E, hE⟩ := exists_finiteDVRExtension_split O hT
    exact 𝒢.mem_integralPoints_of_forall_pow E (h𝒢.groupLikeSetSpan_localRing_eq_top E hE) hg

section LocalField

open ValuativeRel
open scoped TauCeti.PointTopology

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {T : FiniteTypeCommHopfAlgCat.{u, u} E}

/-- **The integral points of a reductive model of a torus over a nonarchimedean local field form its
greatest compact subgroup.** -/
theorem IsReductive.isGreatest_integralPoints (hT : torusCommHopfAlgProperty E T)
    {𝒢 : SmoothModel 𝒪[E] E T} (h𝒢 : 𝒢.IsReductive) :
    IsGreatest {C : Subgroup (WithConv (T →ₐ[E] E)) | IsCompact (C : Set (WithConv (T →ₐ[E] E)))}
      𝒢.integralPoints := by
  refine ⟨𝒢.isCompact_integralPoints, fun C hC g hg ↦ ?_⟩
  refine (h𝒢.mem_integralPoints_iff_forall_pow hT).2 fun h ↦ ?_
  -- The function `h` is bounded on `C`, which contains the powers of `g`.
  obtain ⟨y, hy0, hy⟩ := (hC.image (PointTopology.continuous_eval_ofConv
    (k := E) (R := E) h)).exists_ne_zero_forall_valuation_le
  obtain ⟨b, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪[E]) y
  have hd0 : algebraMap 𝒪[E] E d ≠ 0 := by simpa using nonZeroDivisors.ne_zero hd
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun n ↦ ⟨⟨d • (g ^ n) h, ?_⟩, rfl⟩⟩
  have := hy _ ⟨g ^ n, pow_mem hg n, rfl⟩
  rw [Algebra.smul_def, Valuation.mem_integer_iff, map_mul]
  refine (mul_le_mul_right this _).trans ?_
  rw [← map_mul, mul_div_cancel₀ _ hd0]
  exact b.property

/-- The integral points of a reductive model of a commutative group over a nonarchimedean local
field are the compact elements of the group of rational points. The group is necessarily a torus. -/
theorem IsReductive.integralPoints_eq_compactElements [_root_.Coalgebra.IsCocomm E T]
    {𝒢 : SmoothModel 𝒪[E] E T} (h𝒢 : 𝒢.IsReductive) :
    𝒢.integralPoints = compactElements (WithConv (T →ₐ[E] E)) := by
  have hT : torusCommHopfAlgProperty E T := h𝒢.genericFiber.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm _ _)
  refine le_antisymm (𝒢.integralPoints.le_compactElements 𝒢.isCompact_integralPoints) fun x hx ↦ ?_
  obtain ⟨C, hC, hxC⟩ := mem_compactElements_iff.1 hx
  exact (h𝒢.isGreatest_integralPoints hT).2 hC hxC

end LocalField

end SmoothModel

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

/-- A hyperspecial subgroup of a torus contains the integral points of every smooth model. -/
theorem IsHyperspecialSubgroup.integralPoints_le {T : FiniteTypeCommHopfAlgCat.{u, u} K}
    (hT : torusCommHopfAlgProperty K T) {P : Subgroup (WithConv (T →ₐ[K] K))}
    (hP : IsHyperspecialSubgroup O P) (𝒢 : SmoothModel O K T) : 𝒢.integralPoints ≤ P := by
  obtain ⟨𝒢', h𝒢', rfl⟩ := (isHyperspecialSubgroup_iff O P).1 hP
  exact h𝒢'.integralPoints_le hT 𝒢

/-- **A torus has at most one hyperspecial subgroup.** -/
theorem IsHyperspecialSubgroup.eq_of_torus {T : FiniteTypeCommHopfAlgCat.{u, u} K}
    (hT : torusCommHopfAlgProperty K T) {P Q : Subgroup (WithConv (T →ₐ[K] K))}
    (hP : IsHyperspecialSubgroup O P) (hQ : IsHyperspecialSubgroup O Q) : P = Q := by
  obtain ⟨𝒢, h𝒢, rfl⟩ := (isHyperspecialSubgroup_iff O P).1 hP
  obtain ⟨𝒢', h𝒢', rfl⟩ := (isHyperspecialSubgroup_iff O Q).1 hQ
  exact le_antisymm (h𝒢'.integralPoints_le hT 𝒢) (h𝒢.integralPoints_le hT 𝒢')

/-- **`(Oˣ)ⁿ` is the unique hyperspecial subgroup of `(Kˣ)ⁿ`.** The integral points of the standard
model `𝔾_{m,O}^n` form the only hyperspecial subgroup of the split torus `𝔾_{m,K}^n`; they are
`(Oˣ)ⁿ` by `SmoothModel.integralPointsSplitTorusEquiv`. -/
theorem isHyperspecialSubgroup_splitTorus_iff {n : ℕ}
    {P : Subgroup (WithConv (DiagonalizableGroup.coordinateRing K
      (SplitTorus.characterGroup (ULift.{u} (Fin n))) →ₐ[K] K))} :
    IsHyperspecialSubgroup O P ↔ P = (SmoothModel.splitTorus O K n).integralPoints := by
  refine ⟨fun hP ↦ hP.eq_of_torus (SplitTorus.splitTorus_coordinateRing K _).torus
    (SmoothModel.isHyperspecialSubgroup_splitTorus O K n), ?_⟩
  rintro rfl
  exact SmoothModel.isHyperspecialSubgroup_splitTorus O K n

end TauCeti.IntegralModel
