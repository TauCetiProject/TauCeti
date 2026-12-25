/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Primitive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Solvable.PrimitiveWeight
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Torus.Complement
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.AdditiveGroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Complements of the unipotent radical of a solvable group

Let `G` be a smooth connected solvable affine group of finite type over an algebraically closed
field, with unipotent radical `U`. The quotient `G ⧸ U` is a torus. This file proves that some
closed subgroup of `G` maps isomorphically onto `G ⧸ U`. There is no hypothesis on the
characteristic. For a group in characteristic zero that need not be solvable, whose quotient by the
unipotent radical is linearly reductive, see
`TauCeti.FiniteTypeCommHopfAlgCat.exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient`.

Let `F` be a closed subgroup of `G` that maps onto `G ⧸ U` and is minimal with this property. It is
reduced and connected, as the reduction and the identity component of `F` also map onto the
connected group `G ⧸ U`. Suppose that `N = R_u(F)` is nontrivial. By
`TauCeti.HopfIdeal.exists_isPrimitiveElem_conj_eq` there is a nontrivial homomorphism `x : N → 𝔾ₐ`
whose kernel `K` is normal in `F`. Then `F ⧸ K` is an extension of the torus `F ⧸ N` by `𝔾ₐ`, which
splits (`TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_isReduced_of_linearlyReductive`).
The preimage in `F` of a section is a proper subgroup of `F` that maps onto `F ⧸ N`, hence onto its
quotient `G ⧸ U`, a contradiction. So `N` is trivial, `F` is a torus, and it meets `U` trivially.

Coordinate rings reverse arrows: a closed subgroup is cut out by a Hopf ideal, a minimal subgroup
has a maximal ideal, and a homomorphism of affine groups is surjective when its coordinate map is
injective.

## Main declarations

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient_of_isSolvable`: the
  unipotent radical of a smooth connected solvable group has a complement.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- Let `p` represent a homomorphism from `F` onto `Spec D` with kernel `N`, let `X` represent a
homomorphism from `N` onto a group `V`, and let `j` represent the quotient of `F` by the kernel `K`
of `X`. Then `F ⧸ K` is an extension of `Spec D` by `V`. -/
private theorem exists_isShortExact {F D E V : _root_.CommHopfAlgCat.{u} k} {I : HopfIdeal k F}
    (p : D ⟶ F) (hp : Function.Injective p.hom) (hpI : CommHopfAlgCat.kernelHopfIdeal p = I)
    (X : V ⟶ CommHopfAlgCat.quotient F I) (hX : X.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (j : E ⟶ F) (hj : j.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hjK : CommHopfAlgCat.kernelHopfIdeal j = (CommHopfAlgCat.kernelHopfIdeal X).comapOfSurjective
      (CommHopfAlgCat.mkQuotient F I).hom (CommHopfAlgCat.mkQuotient_surjective F I)) :
    ∃ (p₁ : D ⟶ E) (i : E ⟶ V), p₁ ≫ j = p ∧ CommHopfAlgCat.IsShortExact p₁ i := by
  obtain ⟨p₁, hp₁, -⟩ :=
    (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat j p hj).mpr (by
      rw [hpI, hjK]
      intro x hx
      rw [HopfIdeal.mem_comapOfSurjective, (CommHopfAlgCat.mkQuotient_eq_zero_iff F I x).mpr hx]
      exact zero_mem _)
  have hjq : CommHopfAlgCat.kernelHopfIdeal (j ≫ CommHopfAlgCat.mkQuotient F I) =
      CommHopfAlgCat.kernelHopfIdeal X := by
    rw [CommHopfAlgCat.kernelHopfIdeal_comp, hjK, HopfIdeal.map_comapOfSurjective]
  obtain ⟨i, hi, -⟩ :=
    (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat X _ hX).mpr hjq.le
  have hp₁inj : Function.Injective p₁.hom := by
    rw [← hp₁, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at hp
    exact hp.of_comp
  refine ⟨p₁, i, hp₁, p₁.faithfullyFlat_of_injective hp₁inj, ?_, ?_⟩
  · rw [_root_.CommHopfAlgCat.Hom.surjective_iff_kernelHopfIdeal_eq_augmentation]
    apply HopfIdeal.map_injective_of_faithfullyFlat X.hom hX
    beta_reduce
    rw [← CommHopfAlgCat.kernelHopfIdeal_comp, hi, hjq, CommHopfAlgCat.kernelHopfIdeal_def]
  · ext x
    have h1 : i.hom x = 0 ↔ j.hom x ∈ I := by
      rw [← CommHopfAlgCat.mkQuotient_eq_zero_iff F I, ← map_eq_zero_iff X.hom hX.injective]
      exact (congrArg (· = 0) congr($(hi).hom x)).to_iff
    have h2 : j.hom x ∈ I ↔ x ∈ CommHopfAlgCat.kernelHopfIdeal p₁ := by
      rw [← hpI, ← hp₁, CommHopfAlgCat.kernelHopfIdeal_comp]
      exact HopfIdeal.mem_map_iff_of_faithfullyFlat j.hom hj
    exact h1.trans h2

/-- Let `j` represent a quotient `F → E'`, where `E'` is a split extension of `Spec D` by a
nontrivial group. The preimage in `F` of the section is a proper closed subgroup that still maps
onto `Spec D`. -/
private theorem exists_ne_bot_injective_of_comp_eq_id {F D E V : _root_.CommHopfAlgCat.{u} k}
    {p₁ : D ⟶ E} {i : E ⟶ V} (hex : CommHopfAlgCat.IsShortExact p₁ i) {v : V}
    (hv : v ≠ algebraMap k V (Coalgebra.counit (R := k) v)) {σ : E ⟶ D} (hσ : p₁ ≫ σ = 𝟙 D)
    (j : E ⟶ F) (hj : j.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    ∃ J : HopfIdeal k F, J ≠ ⊥ ∧
      Function.Injective ((p₁ ≫ j) ≫ CommHopfAlgCat.mkQuotient F J).hom := by
  have hσ' (d : D) : σ.hom (p₁.hom d) = d := congr($(hσ).hom d)
  have hσs : Function.Surjective σ.hom := fun d ↦ ⟨_, hσ' d⟩
  let S : HopfIdeal k E := HopfIdeal.kerOfSurjective σ.hom hσs
  refine ⟨S.map j.hom, fun hbot ↦ hv ?_, (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_⟩
  · -- Otherwise `σ` is injective, hence `p₁` is surjective, and `V` is trivial.
    have hS (x : E) (hx : σ.hom x = 0) : x = 0 := by
      have := HopfIdeal.mem_map_of_mem j.hom ((HopfIdeal.mem_kerOfSurjective ..).mpr hx : x ∈ S)
      rw [hbot] at this
      exact (map_eq_zero_iff j.hom hj.injective).mp (HopfIdeal.mem_bot.mp this)
    obtain ⟨x, rfl⟩ := hex.surjective v
    have hp₁s : p₁.hom (σ.hom x) = x :=
      sub_eq_zero.mp (hS _ (by rw [map_sub, hσ', sub_self]))
    have h1 : i.hom (p₁.hom (σ.hom x)) = algebraMap k V (Coalgebra.counit (R := k) (σ.hom x)) :=
      congr($(hex.comp_eq_unit_comp_counit).hom (σ.hom x))
    rw [hp₁s] at h1
    rw [h1, Bialgebra.counit_algebraMap]
  · rw [Category.assoc] at hd
    have hd' : j.hom (p₁.hom d) ∈ S.map j.hom :=
      (CommHopfAlgCat.mkQuotient_eq_zero_iff F _ _).mp hd
    rw [← hσ' d]
    exact (HopfIdeal.mem_kerOfSurjective ..).mp
      ((HopfIdeal.mem_map_iff_of_faithfullyFlat j.hom hj).mp hd')

/-- Let `N` be a nontrivial smooth connected unipotent normal subgroup of the smooth connected
solvable group `F`, with linearly reductive quotient `Spec D`. Then some proper closed subgroup of
`F` still maps onto `Spec D`, that is, its coordinate algebra contains `D`.

There are a normal subgroup `K` of `F` contained in `N` and a nontrivial homomorphism `N → 𝔾ₐ` with
kernel `K`. So `F ⧸ K` is an extension of `Spec D` by `𝔾ₐ`, which splits, and the subgroup is the
preimage in `F` of a section. -/
private theorem exists_ne_bot_injective_comp_mkQuotient [IsAlgClosed k]
    {F : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced F] [ConnectedSpace (PrimeSpectrum F)]
    [Group.IsSolvable (WithConv (F →ₐ[k] k))] {I : HopfIdeal k F}
    (hI : HopfIdeal.IsUnipotentRadicalCandidate F I) (hne : I ≠ HopfIdeal.augmentation k F)
    {D : _root_.CommHopfAlgCat.{u} k} (hD : linearlyReductiveCommHopfAlgProperty k D)
    (p : D ⟶ F.obj) (hp : Function.Injective p.hom) (hpI : CommHopfAlgCat.kernelHopfIdeal p = I) :
    ∃ J : HopfIdeal k F, J ≠ ⊥ ∧
      Function.Injective (p ≫ CommHopfAlgCat.mkQuotient F.obj J).hom := by
  have : IsReduced D := isReduced_of_injective p.hom hp
  have := hI.isDomain
  obtain ⟨f, χ, hprim, hfI, hweight⟩ :=
    HopfIdeal.exists_isPrimitiveElem_conj_eq hI.isNormal hI.unipotent hne
  have hf0 : (CommHopfAlgCat.mkQuotient F.obj I).hom f ≠ 0 := fun h0 ↦
    hfI ((CommHopfAlgCat.mkQuotient_eq_zero_iff F.obj I f).mp h0)
  -- The homomorphism `X` from the normal subgroup `N` to `𝔾ₐ`, and its kernel `K`.
  let X : _root_.CommHopfAlgCat.of k (SymmetricAlgebra k k) ⟶ CommHopfAlgCat.quotient F.obj I :=
    _root_.CommHopfAlgCat.ofHom (AdditiveGroup.ofPrimitiveElem hprim)
  have hX := X.faithfullyFlat_of_injective
    (AdditiveGroup.ofPrimitiveElem_injective hprim (hprim.transcendental hf0))
  have hK := hI.isNormal.comapOfSurjective_ofPrimitive hprim hweight
  have hj := CommHopfAlgCat.faithfullyFlat_coinvariantsι hK
  -- The extension `1 → 𝔾ₐ → F ⧸ K → F ⧸ N → 1` splits.
  obtain ⟨p₁, i, hp₁, hex⟩ := exists_isShortExact p hp hpI X hX _ hj (by
    rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hK,
      AdditiveGroup.kernelHopfIdeal_ofPrimitiveElem hprim])
  obtain ⟨σ, hσ⟩ := hex.exists_comp_eq_id_of_isReduced_of_linearlyReductive hD
  rw [← hp₁]
  refine exists_ne_bot_injective_of_comp_eq_id hex (v := SymmetricAlgebra.ι k k 1)
    (fun h ↦ hf0 ?_) hσ _ hj
  rw [(SymmetricAlgebra.isPrimitiveElem_ι (R := k) (1 : k)).counit_eq_zero, map_zero] at h
  rw [← AdditiveGroup.ofPrimitiveElem_ι_one hprim, h, map_zero]

/-- A dominant homomorphism from an affine group to an integral group stays dominant on the identity
component, whose coordinate algebra is a localization, hence flat. -/
private theorem injective_comp_mkQuotient_identityComponent
    {F : FiniteTypeCommHopfAlgCat.{u, u} k} {D : _root_.CommHopfAlgCat.{u} k} [IsDomain D]
    (p : D ⟶ F.obj) (hp : Function.Injective p.hom) :
    Function.Injective (p ≫ CommHopfAlgCat.mkQuotient F.obj
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := F))).hom := by
  let C := FiniteTypeCommHopfAlgCat.identityComponent F
  have hloc := FiniteTypeCommHopfAlgCat.isLocalization_away_identityComponent F
  have hflat : (algebraMap F C).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat C (.powers (PrimeSpectrum.connectedComponentIdempotent (R := F)
      (Bialgebra.augmentationPoint k F))))
  let _ := (p.hom : D →+* F).toAlgebra
  let _ := ((algebraMap F C).comp (p.hom : D →+* F)).toAlgebra
  have : Module.Flat D C := RingHom.Flat.comp (p.faithfullyFlat_of_injective hp).flat hflat
  have : Nontrivial C :=
    (FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent F).toNonempty.elim fun x ↦
      x.nontrivial
  refine (injective_iff_map_eq_zero (algebraMap D C)).mpr fun d hd ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one] at hd
  exact (smul_eq_zero.mp hd).resolve_right one_ne_zero

/-- A surjective homomorphism from `G` to `Spec D` restricts to a surjective homomorphism on some
closed subgroup, none of whose proper closed subgroups maps onto `Spec D`. -/
private theorem exists_minimal_injective_comp_mkQuotient {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    {D : _root_.CommHopfAlgCat.{u} k} (p : D ⟶ G.obj) (hp : Function.Injective p.hom) :
    ∃ J : HopfIdeal k G, Function.Injective (p ≫ CommHopfAlgCat.mkQuotient G.obj J).hom ∧
      ∀ S : HopfIdeal k (CommHopfAlgCat.quotient G.obj J),
        Function.Injective ((p ≫ CommHopfAlgCat.mkQuotient G.obj J) ≫
          CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient G.obj J) S).hom → S = ⊥ := by
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  obtain ⟨J, hJ, hmax⟩ := (InvImage.wf (fun J : HopfIdeal k G ↦ J.toIdeal)
    (wellFounded_gt (α := Ideal G))).has_min
      {J | Function.Injective (p ≫ CommHopfAlgCat.mkQuotient G.obj J).hom} ⟨⊥, by
        refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ (map_eq_zero_iff p.hom hp).mp ?_
        exact HopfIdeal.mem_bot.mp ((CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj ⊥ _).mp hd)⟩
  refine ⟨J, hJ, fun S hS ↦ ?_⟩
  let q := CommHopfAlgCat.mkQuotient G.obj J
  have hq : Function.Surjective q.hom := CommHopfAlgCat.mkQuotient_surjective G.obj J
  -- The preimage in `G` of the subgroup cut out by `S` contradicts the choice of `J`.
  let J₁ := S.comapOfSurjective q.hom hq
  have hJJ₁ : J ≤ J₁ := fun x hx ↦ by
    rw [HopfIdeal.mem_comapOfSurjective, (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J x).mpr hx]
    exact zero_mem _
  have hJ₁ : Function.Injective (p ≫ CommHopfAlgCat.mkQuotient G.obj J₁).hom := by
    refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ (map_eq_zero_iff _ hS).mp ?_
    exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ S _).mpr (HopfIdeal.mem_comapOfSurjective
      (f := q.hom) (hf := hq).mp ((CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J₁ _).mp hd))
  have hle : J₁ ≤ J := by
    by_contra hle
    exact hmax J₁ hJ₁ (lt_of_le_not_ge (HopfIdeal.toIdeal_le_toIdeal.mpr hJJ₁)
      fun h ↦ hle (HopfIdeal.toIdeal_le_toIdeal.mp h))
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨y, rfl⟩ := hq x
  rw [(CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J y).mpr
    (hle (HopfIdeal.mem_comapOfSurjective.mpr hx))]
  exact zero_mem _

/-- A group that maps onto an integral group and has no proper closed subgroup with this property is
reduced and connected. -/
private theorem isReduced_and_connectedSpace_of_minimal [PerfectField k]
    {F : FiniteTypeCommHopfAlgCat.{u, u} k} {D : _root_.CommHopfAlgCat.{u} k} [IsDomain D]
    (p : D ⟶ F.obj) (hp : Function.Injective p.hom)
    (hmin : ∀ S : HopfIdeal k F,
      Function.Injective (p ≫ CommHopfAlgCat.mkQuotient F.obj S).hom → S = ⊥) :
    IsReduced F ∧ ConnectedSpace (PrimeSpectrum F) := by
  constructor
  · have h := hmin (HopfIdeal.reduction k F) <| (injective_iff_map_eq_zero _).mpr fun d hd ↦ by
      have hd' := (HopfIdeal.mem_reduction k _).mp
        ((CommHopfAlgCat.mkQuotient_eq_zero_iff F.obj _ _).mp hd)
      exact ((IsNilpotent.map_iff hp).mp hd').eq_zero
    exact ⟨fun x hx ↦ HopfIdeal.mem_bot.mp (h ▸ (HopfIdeal.mem_reduction k _).mpr hx)⟩
  · exact HopfAlgebra.identityComponentHopfIdeal_eq_bot_iff_connectedSpace.mp
      (hmin _ (injective_comp_mkQuotient_identityComponent p hp))

/-- A smooth connected solvable group that maps onto a diagonalizable group and has no proper closed
subgroup with this property has trivial unipotent radical. -/
private theorem unipotentRadicalDefiningIdeal_eq_augmentation_of_minimal [IsAlgClosed k]
    {F D : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced F] [ConnectedSpace (PrimeSpectrum F)]
    [Group.IsSolvable (WithConv (F →ₐ[k] k))]
    (hD : DiagonalizableGroup.groupLikeSpannedProperty k D)
    (p : D.obj ⟶ F.obj) (hp : Function.Injective p.hom)
    (hmin : ∀ S : HopfIdeal k F,
      Function.Injective (p ≫ CommHopfAlgCat.mkQuotient F.obj S).hom → S = ⊥) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal F = HopfIdeal.augmentation k F := by
  by_contra hU
  have hcand :=
    FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal F
  have hN := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal F
  have hπ := CommHopfAlgCat.faithfullyFlat_coinvariantsι hN
  let π := CommHopfAlgCat.coinvariantsι hN
  have hπker : CommHopfAlgCat.kernelHopfIdeal π = _ :=
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN
  obtain ⟨S, hS, hSinj⟩ := exists_ne_bot_injective_comp_mkQuotient hcand hU
    (FiniteTypeCommHopfAlgCat.torus_coinvariants_unipotentRadical F).linearlyReductive π
    hπ.injective hπker
  -- The diagonalizable group `Spec D` is a quotient of `F ⧸ R_u(F)`.
  have hle : CommHopfAlgCat.kernelHopfIdeal p ≤ CommHopfAlgCat.kernelHopfIdeal π := by
    rw [hπker, CommHopfAlgCat.kernelHopfIdeal_le_iff]
    refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun d ↦ ?_)
    exact hcand.unipotent.apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff k D).mp hD) _ d
  obtain ⟨δ, rfl, -⟩ :=
    (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat π p hπ).mpr hle
  refine hS (hmin S ?_)
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at hp
  rw [Category.assoc, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact hSinj.comp hp.of_comp

/-- **Complements of a unipotent kernel.** Let `p` represent a surjective homomorphism from a smooth
connected solvable group `G` to a diagonalizable group, with smooth unipotent kernel. Then some
closed subgroup of `G` maps isomorphically onto the diagonalizable group: a minimal closed subgroup
that maps onto it. -/
private theorem exists_bijective_comp_mkQuotient [IsAlgClosed k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] {D : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hD : DiagonalizableGroup.groupLikeSpannedProperty k D)
    (p : D.obj ⟶ G.obj) (hp : Function.Injective p.hom)
    (hker : smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p))) :
    ∃ J : HopfIdeal k G, Function.Bijective (p ≫ CommHopfAlgCat.mkQuotient G.obj J).hom := by
  have hGdom : IsDomain G := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k G.obj
  have hDdom : IsDomain D := hp.isDomain (p.hom : D →+* G)
  -- A minimal closed subgroup `F` that maps onto `Spec D`.
  obtain ⟨J, hJ, hmin⟩ := exists_minimal_injective_comp_mkQuotient p hp
  let F := FiniteTypeCommHopfAlgCat.quotient G J
  obtain ⟨hFred, hFconn⟩ := isReduced_and_connectedSpace_of_minimal (F := F) _ hJ hmin
  have hFsolv : Group.IsSolvable (WithConv (F →ₐ[k] k)) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (CommHopfAlgCat.quotientPointsHom G.obj J (CommAlgCat.of k k)).hom)
      (CommHopfAlgCat.quotientPointsHom_injective G.obj J (CommAlgCat.of k k))
  have hFsm : Algebra.Smooth k F := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k F.obj)
  have hU := unipotentRadicalDefiningIdeal_eq_augmentation_of_minimal (F := F) hD _ hJ hmin
  -- So `F` is a torus, and it meets the unipotent radical of `G` trivially.
  have hFtorus : torusCommHopfAlgProperty k F :=
    reductiveCommHopfAlgProperty.torus_of_geometricallySolvable
      ((reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k F).mpr
        ⟨hFsm, (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k F.obj).mpr hFconn,
          hU⟩)
      (geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed F.obj)
  exact ⟨J, hJ, FiniteTypeCommHopfAlgCat.comp_mkQuotient_surjective_of_groupLikeSpanned p hker
    ((torusCommHopfAlgProperty.split k _ hFtorus).groupLikeSpanned k _)⟩

namespace FiniteTypeCommHopfAlgCat

/-- **The unipotent radical of a solvable group has a complement**, in every characteristic. Let `G`
be a smooth connected solvable affine group of finite type over an algebraically closed field. Some
Hopf ideal `J` cuts out a closed subgroup that maps isomorphically onto the torus `G ⧸ R_u(G)`
(Milne, Theorem 16.33(d)). -/
theorem exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient_of_isSolvable [IsAlgClosed k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] :
    ∃ J : HopfIdeal k G,
      IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
        CommHopfAlgCat.mkQuotient G.obj J) := by
  have hN := isNormal_unipotentRadicalDefiningIdeal G
  obtain ⟨J, hJ⟩ := exists_bijective_comp_mkQuotient
    (groupLikeSpannedProperty_coinvariants_unipotentRadical G) (CommHopfAlgCat.coinvariantsι hN)
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN).injective (by
      rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN]
      exact (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).smoothUnipotent)
  exact ⟨J, (ConcreteCategory.isIso_iff_bijective _).mpr hJ⟩

end FiniteTypeCommHopfAlgCat

end TauCeti
