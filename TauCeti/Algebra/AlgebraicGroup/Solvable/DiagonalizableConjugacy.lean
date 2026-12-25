/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Solvable.PrimitiveWeight
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Conjugacy of diagonalizable subgroups of solvable groups

Let `G` be a smooth connected solvable affine group of finite type over an algebraically closed
field `k`, and let `N` be a smooth connected unipotent normal subgroup of `G`. This file proves that
two homomorphisms `u` and `s` from a diagonalizable group `D` to `G` that agree modulo `N` are
conjugate by a rational point of `N`. Hence, if `T` is a closed subgroup that maps isomorphically
onto the quotient of `G` by its unipotent radical `U`, every diagonalizable closed subgroup of `G`
is conjugate into `T` by a rational point of `U`. There is no hypothesis on the characteristic, and
`D` may be nonreduced or disconnected. For a group in characteristic zero that need not be solvable,
see `TauCeti.FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso`.

The proof is by induction on `N`. If `N` is nontrivial, there is a homomorphism `x : N → 𝔾ₐ` with
nonzero differential on which `G` acts through a character `χ`
(`TauCeti.HopfIdeal.exists_isPrimitiveElem_cotangentMap_ne_zero_conj_eq`). The ratio `n = u s⁻¹` is
a crossed homomorphism `D → N`, so `x ∘ n` is a crossed homomorphism from `D` to `𝔾ₐ`, twisted by
`χ ∘ s`. As `D` is diagonalizable, it is a coboundary. As `k` is algebraically closed, a conjugate
of `u` by a rational point of `N` therefore agrees with `s` modulo the kernel `K` of `x`, which is
normal in `G`, and smooth because the differential of `x` is nonzero. The group `K` may be
disconnected, but `u` and `s` agree even modulo its identity component `K°`: the finite group
`K ⧸ K°` is normal in the connected group `G ⧸ K°`, hence central, so `n` induces a homomorphism
from `D` to this unipotent group, which is trivial. The induction hypothesis applies to `K°`.

Coordinate rings reverse arrows: a homomorphism `D → G` is a bialgebra homomorphism out of the
coordinate algebra of `G`, regarded as a point of `G` with values in the coordinate algebra `B` of
`D`, and `D` is diagonalizable when `B` is spanned by its group-like elements.

## Main declarations

* `TauCeti.mul_inv_mem_quotientPointsSubgroup_identityComponent`: two homomorphisms from a
  diagonalizable group that agree modulo a normal unipotent subgroup agree modulo its identity
  component.
* `TauCeti.exists_conj_eq_of_mul_inv_mem_quotientPointsSubgroup`: two homomorphisms from a
  diagonalizable group that agree modulo a smooth connected unipotent normal subgroup are conjugate
  by one of its rational points.
* `TauCeti.FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso_of_isSolvable`: diagonalizable
  subgroups are conjugate into a complement of the unipotent radical.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k]

section Cocycle

variable {H B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing B] [Bialgebra k B]

/-- A bialgebra homomorphism is multiplicative at the universal pair of points of its target. -/
private theorem mapValue_comulAlgHom (u : H →ₐc[k] B) :
    AlgHom.mapValue (Bialgebra.comulAlgHom k B) (toConv u.toAlgHom) =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft (toConv u.toAlgHom) *
        AlgHom.mapValue Algebra.TensorProduct.includeRight (toConv u.toAlgHom) := by
  apply WithConv.ofConv_injective
  ext x
  have hl : (AlgHom.mapValue (Bialgebra.comulAlgHom k B) (toConv u.toAlgHom)).ofConv x =
      Coalgebra.comul (R := k) (u x) := by simp [AlgHom.mapValue_apply]
  rw [AlgHom.convMul_apply, hl, ← CoalgHomClass.map_comp_comul_apply u x]
  generalize Coalgebra.comul (R := k) x = t
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [AlgHom.mapValue_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The ratio `n = u s⁻¹` of two homomorphisms is a crossed homomorphism:
`n (t₁ t₂) = n(t₁) (s(t₁) n(t₂) s(t₁)⁻¹)`. -/
private theorem mapValue_comulAlgHom_mul_inv (u s : H →ₐc[k] B) :
    AlgHom.mapValue (Bialgebra.comulAlgHom k B) (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹) =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft
          (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹) *
        (AlgHom.mapValue Algebra.TensorProduct.includeLeft (toConv s.toAlgHom) *
          AlgHom.mapValue Algebra.TensorProduct.includeRight
            (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹) *
          (AlgHom.mapValue Algebra.TensorProduct.includeLeft (toConv s.toAlgHom))⁻¹) := by
  simp only [map_mul, map_inv, mapValue_comulAlgHom]
  group

/-- Composing with conjugation by a rational point conjugates a homomorphism by that point. -/
private theorem toConv_comp_pointConjugationBialgEquiv (u : H →ₐc[k] B)
    (y : WithConv (H →ₐ[k] k)) :
    toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom =
      AlgHom.mapValue (Algebra.ofId k B) y * toConv u.toAlgHom *
        (AlgHom.mapValue (Algebra.ofId k B) y)⁻¹ := by
  rw [← HopfAlgebra.comp_pointConjugationAlgHom,
    ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  rfl

end Cocycle

/-- An element `b` with `Δ b = b ⊗ 1 + γ ⊗ b` of a bialgebra spanned by group-like elements is a
multiple of `1 - γ`: a crossed homomorphism from a diagonalizable group to `𝔾ₐ`, twisted by the
character `γ`, is a coboundary. -/
private theorem exists_eq_smul_one_sub {B : Type*} [CommRing B] [Bialgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) {γ b : B}
    (hb : Coalgebra.comul (R := k) b = b ⊗ₜ[k] 1 + γ ⊗ₜ[k] b) : ∃ β : k, b = β • (1 - γ) := by
  classical
  let e := Subcoalgebra.groupLikeBasis hB
  let φ : B →ₗ[k] k := e.coord 1
  have h1 (x : B) : TensorProduct.rid k B (φ.lTensor B (Coalgebra.comul (R := k) x)) =
      φ x • 1 := by
    refine LinearMap.congr_fun (f := (TensorProduct.rid k B).toLinearMap ∘ₗ φ.lTensor B ∘ₗ
      Coalgebra.comul) (g := φ.smulRight 1) (e.ext fun g ↦ ?_) x
    have hφg : φ g.val = if g = 1 then 1 else 0 := by
      simp [φ, e, Finsupp.single_apply, eq_comm]
    simp only [e, Subcoalgebra.groupLikeBasis_apply, LinearMap.comp_apply,
      g.isGroupLikeElem_val.comul_eq_tmul_self, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul, LinearMap.smulRight_apply, hφg]
    split_ifs with h
    · rw [h, GroupLike.val_one]
    · rw [zero_smul, zero_smul]
  refine ⟨φ b, ?_⟩
  have h := h1 b
  have hφ1 : φ 1 = 1 := by
    have : e.repr (1 : GroupLike k B).val = Finsupp.single 1 1 :=
      Subcoalgebra.groupLikeBasis_repr_val hB 1
    simpa [φ] using congrArg (· 1) this
  rw [hb, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, TensorProduct.rid_tmul, hφ1, one_smul] at h
  rw [smul_sub, ← h]
  abel

/-- Two homomorphisms from a diagonalizable group that agree modulo a central unipotent subgroup are
equal. -/
private theorem mul_inv_eq_one_of_isCentral {Q : _root_.CommHopfAlgCat.{u} k} {F : HopfIdeal k Q}
    (hF : F.IsCentral) (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient Q F))
    {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : Q →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup Q F (CommAlgCat.of k B)) :
    toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ = 1 := by
  let n : WithConv (Q →ₐ[k] B) := toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹
  have hc : HopfAlgebra.IsCentralPoint n :=
    CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup Q F hF (CommAlgCat.of k B) h
  -- As `n` is central, it is a homomorphism.
  have hmul : AlgHom.mapValue (Bialgebra.comulAlgHom k B) n =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft n *
        AlgHom.mapValue Algebra.TensorProduct.includeRight n := by
    rw [mapValue_comulAlgHom_mul_inv, ← (hc.commute_mapValue _ _).eq, mul_inv_cancel_right]
  have hcounit (v : Q →ₐc[k] B) :
      AlgHom.mapValue (Bialgebra.counitAlgHom k B) (toConv v.toAlgHom) = 1 := by
    apply WithConv.ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply]
  have hone : AlgHom.mapValue (Bialgebra.counitAlgHom k B) n = 1 := by
    rw [map_mul, map_inv, hcounit, hcounit, one_mul, inv_one]
  let ν : Q →ₐc[k] B := .ofAlgHom n.ofConv
    (AlgHom.ext fun x ↦ by
      simpa [AlgHom.mapValue_apply] using congr(($hone).ofConv x)) (AlgHom.ext fun x ↦ by
      have hx := congr(($hmul).ofConv x)
      rw [AlgHom.convMul_apply] at hx
      refine Eq.trans ?_ (hx.symm.trans (by simp [AlgHom.mapValue_apply]))
      rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      generalize Coalgebra.comul (R := k) x = t
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp [AlgHom.mapValue_apply]
      | add a b ha hb => simp only [map_add, ha, hb])
  have hνF (x : Q) (hx : x ∈ F) : ν x = 0 :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff Q F _ _).mp h x hx
  -- A homomorphism from a diagonalizable group to a unipotent group is trivial.
  have htriv := hU.bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top hB
    (CommHopfAlgCat.liftQuotient F (_root_.CommHopfAlgCat.ofHom ν :
      Q ⟶ _root_.CommHopfAlgCat.of k B) hνF).hom
  apply WithConv.ofConv_injective
  ext x
  have hx := DFunLike.congr_fun htriv ((CommHopfAlgCat.mkQuotient Q F).hom x)
  simpa [ν] using hx

/-- The assertion of `mul_inv_mem_quotientPointsSubgroup_identityComponent`, for a given quotient
map by the identity component. -/
private theorem mapDomain_mul_inv_eq_one
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum G)]
    {K : HopfIdeal k G} (hK : K.IsNormal) [IsReduced (FiniteTypeCommHopfAlgCat.quotient G K)]
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj K))
    {Q : _root_.CommHopfAlgCat.{u} k} (π : Q ⟶ G.obj) (hπ : Function.Injective π.hom)
    (hker : CommHopfAlgCat.kernelHopfIdeal π = K.identityComponent)
    {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj K (CommAlgCat.of k B)) :
    BialgHom.mapDomain π.hom (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹) = 1 := by
  let F : HopfIdeal k Q := K.comap π.hom
  have hF : F.IsNormal := hK.comap_of_injective π.hom hπ
  let j : CommHopfAlgCat.quotient Q F ⟶ CommHopfAlgCat.quotient G.obj K :=
    CommHopfAlgCat.quotientMap F K π (HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp hx)
  have hjmk (x : Q) : j.hom ((CommHopfAlgCat.mkQuotient Q F).hom x) =
      (CommHopfAlgCat.mkQuotient G.obj K).hom (π.hom x) := CommHopfAlgCat.quotientMap_mk F K π _ x
  have hj : Function.Injective j.hom := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective Q F y
    rw [hjmk, CommHopfAlgCat.mkQuotient_eq_zero_iff] at hy
    exact (CommHopfAlgCat.mkQuotient_eq_zero_iff Q F x).mpr (HopfIdeal.mem_comap.mpr hy)
  have hFred : IsReduced (CommHopfAlgCat.quotient Q F) :=
    isReduced_of_injective j.hom hj
  -- `F` is the image of the component group of `K`, hence finite.
  have hFfin : Module.Finite k (CommHopfAlgCat.quotient Q F) := by
    let I := HopfAlgebra.identityComponentHopfIdeal (k := k)
      (H := FiniteTypeCommHopfAlgCat.quotient G K)
    have := FiniteTypeCommHopfAlgCat.moduleFinite_coinvariants_of_le_identityComponentHopfIdeal
      (FiniteTypeCommHopfAlgCat.quotient G K) I le_rfl
    have hrange (y) : j.hom y ∈ I.coinvariants := by
      obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective Q F y
      rw [hjmk]
      refine (HopfIdeal.forall_hom_mem_coinvariants_iff
        (π ≫ CommHopfAlgCat.mkQuotient G.obj K)).mpr ?_ x
      rw [CommHopfAlgCat.kernelHopfIdeal_comp, hker, HopfIdeal.map_le_iff]
      exact fun x hx ↦ (HopfIdeal.mem_identityComponent K x).mp hx
    exact Module.Finite.of_injective
      (LinearMap.codRestrict (Subalgebra.toSubmodule I.coinvariants) j.hom.toLinearMap hrange)
      fun a b hab ↦ hj congr(($hab).val)
  have hFU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient Q F) :=
    hU.of_injective j.hom hj
  have : ConnectedSpace (PrimeSpectrum Q) :=
    RingHom.connectedSpace_primeSpectrum_of_injective (π.hom : Q →+* G) hπ
  have hcent : F.IsCentral := hF.isCentral_of_finite_of_isReduced_of_connectedSpace
  have hcomp (v : G →ₐc[k] B) : BialgHom.mapDomain π.hom (toConv v.toAlgHom) =
      toConv (v.comp π.hom).toAlgHom := by
    rw [BialgHom.mapDomain_apply]; rfl
  rw [map_mul, map_inv, hcomp, hcomp]
  refine mul_inv_eq_one_of_isCentral hcent hFU hB _ _ ?_
  rw [← hcomp, ← hcomp, ← map_inv, ← map_mul, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [BialgHom.mapDomain_apply_apply]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj K _ _).mp h _
    (HopfIdeal.mem_comap.mp hx)

/-- **Homomorphisms from a diagonalizable group that agree modulo a normal unipotent subgroup agree
modulo its identity component.** Let `K` cut out a reduced unipotent normal subgroup `N` of a
reduced connected affine group `G` of finite type over an algebraically closed field, and let `u`
and `s` be homomorphisms from a diagonalizable group to `G`. If `u s⁻¹` takes values in `N`, then it
takes values in the identity component of `N`. -/
theorem mul_inv_mem_quotientPointsSubgroup_identityComponent [IsAlgClosed k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    {K : HopfIdeal k G} (hK : K.IsNormal) [IsReduced (FiniteTypeCommHopfAlgCat.quotient G K)]
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj K))
    {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj K (CommAlgCat.of k B)) :
    toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj K.identityComponent (CommAlgCat.of k B) := by
  have hM := hK.identityComponent
  have hker := CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hM
  have h1 := mapDomain_mul_inv_eq_one hK hU _
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hM).injective hker hB u s h
  rw [← hker, CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor]
  exact MonoidHom.mem_ker.mpr h1

/-- A function whose restriction to a closed subgroup is primitive is additive on its points. -/
private theorem mul_apply_of_isPrimitiveElem {H : _root_.CommHopfAlgCat.{u} k} {I : HopfIdeal k H}
    {f : H} (hf : Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f))
    {A : Type u} [CommRing A] [Algebra k A] {m n : WithConv (H →ₐ[k] A)}
    (hm : m ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A))
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A)) :
    (m * n).ofConv f = m.ofConv f + n.ofConv f := by
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨n, rfl⟩ := hn
  have h (x : WithConv (CommHopfAlgCat.quotient H I →ₐ[k] A)) :
      (ofConv (CommHopfAlgCat.quotientPointsHom H I (CommAlgCat.of k A) x) : H →ₐ[k] A) f =
        x.ofConv ((CommHopfAlgCat.mkQuotient H I).hom f) :=
    CommHopfAlgCat.quotientPointsHom_apply_apply H I (CommAlgCat.of k A) x f
  refine (congrArg (fun x : WithConv (H →ₐ[k] A) ↦ x.ofConv f)
    (map_mul (CommHopfAlgCat.quotientPointsHom H I (CommAlgCat.of k A)).hom m n).symm).trans ?_
  refine (h (m * n)).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (h m) (h n)).symm
  rw [AlgHom.convMul_apply, hf.comul_eq_tmul_add_tmul]
  simp [add_comm]

/-- One step of the induction in `exists_conj_eq_of_mul_inv_mem_quotientPointsSubgroup`: after
conjugation by a point of `N`, the homomorphisms `u` and `s` agree modulo a smaller subgroup. -/
private theorem exists_lt_mul_inv_mem [IsAlgClosed k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] {I : HopfIdeal k G}
    (hI : HopfIdeal.IsUnipotentRadicalCandidate G I) (hne : I ≠ HopfIdeal.augmentation k G)
    {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B)) :
    ∃ M : HopfIdeal k G, I < M ∧ HopfIdeal.IsUnipotentRadicalCandidate G M ∧
      ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k),
        toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom *
            (toConv s.toAlgHom)⁻¹ ∈
          CommHopfAlgCat.quotientPointsSubgroup G.obj M (CommAlgCat.of k B) := by
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient G.obj I)) :=
    hI.geometricallyConnected.connectedSpace
  obtain ⟨hsm, hU⟩ :=
    (smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hI.smoothUnipotent
  have hsm : Algebra.Smooth k (CommHopfAlgCat.quotient G.obj I) := hsm
  have hred : IsReduced (CommHopfAlgCat.quotient G.obj I) := isReduced_of_smooth k _
  have hft : Algebra.FiniteType k (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  have hdom : IsDomain (CommHopfAlgCat.quotient G.obj I) :=
    have := CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k
      (CommHopfAlgCat.quotient G.obj I)
    PrimeSpectrum.isDomain_of_isReduced_of_irreducibleSpace _
  obtain ⟨f, χ, hprim, hcot, hweight⟩ :=
    HopfIdeal.exists_isPrimitiveElem_cotangentMap_ne_zero_conj_eq hI.isNormal hU hne
  have hf0 : (CommHopfAlgCat.mkQuotient G.obj I).hom f ≠ 0 := fun h0 ↦
    hcot (by rw [h0, map_zero])
  -- The value `b` of `f` on the crossed homomorphism `u s⁻¹` is a coboundary.
  set n : WithConv (G →ₐ[k] B) := toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ with hn
  have hsχ (A : Type u) [CommRing A] [Algebra k A] (g m : WithConv (G →ₐ[k] A))
      (hm : m ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k A)) :
      g * m * g⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k A) ∧
        (g * m * g⁻¹).ofConv f = g.ofConv χ * m.ofConv f :=
    ⟨((CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal G.obj I).mp hI.isNormal
      (CommAlgCat.of k A)).conj_mem m hm g, hweight (CommAlgCat.of k A) g m hm⟩
  obtain ⟨β, hβ⟩ : ∃ β : k, n.ofConv f = β • (1 - s χ) := by
    refine exists_eq_smul_one_sub hB ?_
    have hl := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G.obj I
      (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) h
    have hr := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G.obj I
      (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) h
    have hc := hsχ (B ⊗[k] B)
      (AlgHom.mapValue Algebra.TensorProduct.includeLeft (toConv s.toAlgHom)) _ hr
    have := congr(($(mapValue_comulAlgHom_mul_inv u s)).ofConv f)
    rw [mul_apply_of_isPrimitiveElem hprim hl hc.1, hc.2] at this
    simpa [AlgHom.mapValue_apply, hn] using this
  obtain ⟨y₀, hy₀⟩ := hprim.exists_ofConv_eq hf0 (-β)
  let y : WithConv (G →ₐ[k] k) := CommHopfAlgCat.quotientPointsHom G.obj I (CommAlgCat.of k k) y₀
  have hy : y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k) := ⟨y₀, rfl⟩
  have hyf : y.ofConv f = -β :=
    (CommHopfAlgCat.quotientPointsHom_apply_apply G.obj I (CommAlgCat.of k k) y₀ f).trans hy₀
  let K : HopfIdeal k G := (HopfIdeal.ofPrimitive hprim).comapOfSurjective
    (CommHopfAlgCat.mkQuotient G.obj I).hom (CommHopfAlgCat.mkQuotient_surjective G.obj I)
  have hIK : I ≤ K := fun x hx ↦ by
    rw [HopfIdeal.mem_comapOfSurjective, (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj I x).mpr hx]
    exact zero_mem _
  have hfK : f ∈ K := HopfIdeal.mem_comapOfSurjective.mpr (HopfIdeal.self_mem_ofPrimitive hprim)
  have hKpts (A : Type u) [CommRing A] [Algebra k A] (m : WithConv (G →ₐ[k] A)) :
      m ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj K (CommAlgCat.of k A) ↔
        m ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k A) ∧
          m.ofConv f = 0 :=
    HopfIdeal.mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff hprim
      (CommAlgCat.of k A) m
  have hKn : K.IsNormal := hI.isNormal.comapOfSurjective_ofPrimitive hprim hweight
  have hKsm : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G K) := by
    have := hprim.smooth_quotient_ofPrimitive hcot
    let e := _root_.CommHopfAlgCat.ofIso
      ((CommHopfAlgCat.mkQuotient G.obj I).quotientIsoOfSurjective
        (CommHopfAlgCat.mkQuotient_surjective G.obj I) (HopfIdeal.ofPrimitive hprim))
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofClass e).symm
  have hKred : IsReduced (FiniteTypeCommHopfAlgCat.quotient G K) := isReduced_of_smooth k _
  have hKM := HopfIdeal.le_identityComponent K
  have hIM := hIK.trans hKM
  have hquot {J : HopfIdeal k G} (hJ : I ≤ J)
      (hs : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G J)) :
      smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G J) :=
    smoothUnipotentCommHopfAlgProperty_of_surjective k
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe G hJ)
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective G hJ)
      ((geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mpr
        ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hI.smoothUnipotent).2) hs
  have hM : HopfIdeal.IsUnipotentRadicalCandidate G K.identityComponent :=
    .mk hKn.identityComponent K.geometricallyConnected_identityComponent
      (hquot hIM K.smooth_identityComponent)
  refine ⟨K.identityComponent, lt_of_le_not_ge hIM fun hle ↦
    hf0 ((CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj I f).mpr (hle (hKM hfK))), hM, y, hy, ?_⟩
  have hKU :=
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp (hquot hIK hKsm)).2
  refine mul_inv_mem_quotientPointsSubgroup_identityComponent hKn hKU hB _ s ((hKpts B _).mpr ?_)
  set Y : WithConv (G →ₐ[k] B) := AlgHom.mapValue (Algebra.ofId k B) y
  have hY : Y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B) :=
    CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G.obj I (Algebra.ofId k B) hy
  have hYf : Y.ofConv f = -algebraMap k B β := by
    simp [Y, AlgHom.mapValue_apply, hyf, Algebra.ofId_apply]
  have hY' : Y⁻¹.ofConv f = algebraMap k B β := by
    have h1 := mul_apply_of_isPrimitiveElem hprim hY (inv_mem hY)
    have h2 : (1 : WithConv (G →ₐ[k] B)).ofConv f = 0 := by
      have := mul_apply_of_isPrimitiveElem hprim (A := B) (one_mem _) (one_mem _)
      rwa [one_mul, left_eq_add] at this
    rw [mul_inv_cancel, h2, hYf] at h1
    linear_combination -h1
  have hS := hsχ B (toConv s.toAlgHom) Y⁻¹ (inv_mem hY)
  have hu : toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom *
      (toConv s.toAlgHom)⁻¹ = Y * n * (toConv s.toAlgHom * Y⁻¹ * (toConv s.toAlgHom)⁻¹) := by
    have h1 : toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom =
        Y * toConv u.toAlgHom * Y⁻¹ := toConv_comp_pointConjugationBialgEquiv u y
    rw [h1, hn]
    group
  rw [hu]
  have hYn := mul_mem hY h
  refine ⟨mul_mem hYn hS.1, ?_⟩
  rw [mul_apply_of_isPrimitiveElem hprim hYn hS.1, mul_apply_of_isPrimitiveElem hprim hY h, hS.2,
    hYf, hY', hβ]
  simp [Algebra.smul_def]
  ring

/-- **Conjugacy of homomorphisms from a diagonalizable group.** Let `N` be a smooth connected
unipotent normal subgroup of a smooth connected solvable group `G` over an algebraically closed
field, and let `u` and `s` be homomorphisms from a diagonalizable group to `G` that agree modulo
`N`. Then `u` is the conjugate of `s` by a rational point of `N`. -/
theorem exists_conj_eq_of_mul_inv_mem_quotientPointsSubgroup [IsAlgClosed k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] {I : HopfIdeal k G}
    (hI : HopfIdeal.IsUnipotentRadicalCandidate G I) {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B)) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k),
      toConv u.toAlgHom = AlgHom.mapValue (Algebra.ofId k B) y * toConv s.toAlgHom *
        (AlgHom.mapValue (Algebra.ofId k B) y)⁻¹ := by
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  induction hJ : I.toIdeal using WellFoundedGT.induction generalizing I u with
  | ind J IH =>
  subst hJ
  by_cases hne : I = HopfIdeal.augmentation k G
  · refine ⟨1, one_mem _, ?_⟩
    subst hne
    have h1 := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj _ h
    rw [map_one, one_mul, inv_one, mul_one]
    exact mul_inv_eq_one.mp h1
  obtain ⟨M, hIM, hM, y, hy, hyM⟩ := exists_lt_mul_inv_mem hI hne hB u s h
  obtain ⟨z, hz, hzeq⟩ := IH M.toIdeal (lt_of_le_not_ge (HopfIdeal.toIdeal_le_toIdeal.mpr hIM.le)
    fun hle ↦ hIM.not_ge (HopfIdeal.toIdeal_le_toIdeal.mp hle)) hM _ hyM rfl
  refine ⟨y⁻¹ * z, mul_mem (inv_mem hy)
    (CommHopfAlgCat.quotientPointsSubgroup_antitone G.obj _ hIM.le hz), ?_⟩
  rw [toConv_comp_pointConjugationBialgEquiv, mul_inv_eq_iff_eq_mul,
    ← eq_inv_mul_iff_mul_eq] at hzeq
  rw [hzeq, map_mul, map_inv]
  group

/-- Two homomorphisms with the same composite with a homomorphism `ι` agree modulo its kernel. -/
private theorem mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal
    {G Q : _root_.CommHopfAlgCat.{u} k} (ι : Q ⟶ G) {B : Type u} [CommRing B] [HopfAlgebra k B]
    (u s : G ⟶ _root_.CommHopfAlgCat.of k B) (h : ι ≫ u = ι ≫ s) :
    toConv u.hom.toAlgHom * (toConv s.hom.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G (CommHopfAlgCat.kernelHopfIdeal ι)
        (CommAlgCat.of k B) := by
  have hcomp (v : G ⟶ _root_.CommHopfAlgCat.of k B) :
      BialgHom.mapDomain ι.hom (toConv v.hom.toAlgHom) = toConv (ι ≫ v).hom.toAlgHom := by
    rw [BialgHom.mapDomain_apply]; rfl
  rw [CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor]
  refine MonoidHom.mem_ker.mpr ?_
  change BialgHom.mapDomain ι.hom _ = 1
  rw [map_mul, map_inv, hcomp, hcomp, h, mul_inv_cancel]

namespace FiniteTypeCommHopfAlgCat

/-- **Diagonalizable subgroups of a solvable group are conjugate into a complement of the unipotent
radical.** Let `G` be a reduced connected solvable affine group of finite type over an algebraically
closed field, with unipotent radical `U`, and let `J` cut out a closed subgroup `T` that maps
isomorphically onto `G ⧸ U`. For every diagonalizable closed subgroup `T'`, cut out by `J'`, there
is a rational point `y` of `U` with `T' ⊆ y T y⁻¹`. -/
theorem exists_conjugate_le_of_isIso_of_isSolvable [IsAlgClosed k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] {J J' : HopfIdeal k G}
    [IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
      CommHopfAlgCat.mkQuotient G.obj J)]
    (hJ' : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J')) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J.conjugate y ≤ J' := by
  have hN := isNormal_unipotentRadicalDefiningIdeal G
  let ι := CommHopfAlgCat.coinvariantsι hN
  let u := CommHopfAlgCat.mkQuotient G.obj J'
  -- The homomorphism `s` sends a point of `T'` to the point of `T` with the same image modulo `U`.
  let s := CommHopfAlgCat.mkQuotient G.obj J ≫ inv (ι ≫ CommHopfAlgCat.mkQuotient G.obj J) ≫ ι ≫ u
  have hιs : ι ≫ s = ι ≫ u := by rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  obtain ⟨y, hy, h⟩ := exists_conj_eq_of_mul_inv_mem_quotientPointsSubgroup
    (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G)
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mp hJ') u.hom s.hom (by
      rw [← CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN]
      exact mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal ι u s hιs.symm)
  refine ⟨y, hy, fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J' x).mp ?_⟩
  rw [← HopfAlgebra.comp_pointConjugationAlgHom] at h
  refine congr(($h).ofConv x).trans ?_
  have hx0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J _).mpr (HopfIdeal.mem_conjugate.mp hx)
  exact (congrArg (inv (ι ≫ CommHopfAlgCat.mkQuotient G.obj J) ≫ ι ≫ u).hom hx0).trans (map_zero _)

end FiniteTypeCommHopfAlgCat

end TauCeti
