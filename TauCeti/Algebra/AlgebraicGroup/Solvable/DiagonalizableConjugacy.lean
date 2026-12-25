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
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Primitive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Solvable.PrimitiveWeight
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.RingTheory.Smooth.GeometricallyReduced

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
(`TauCeti.HopfIdeal.exists_isPrimitiveElem_cotangentMap_ne_zero_hasWeight`). The ratio `n = u s⁻¹`
is a crossed homomorphism `D → N`, so `x ∘ n` is a crossed homomorphism from `D` to `𝔾ₐ`, twisted by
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
  have hcounit : AlgHom.mapValue (Bialgebra.counitAlgHom k B) n = 1 := by
    have h (v : Q →ₐc[k] B) :
        AlgHom.mapValue (Bialgebra.counitAlgHom k B) (toConv v.toAlgHom) = 1 := by
      apply WithConv.ofConv_injective
      ext x
      simp [AlgHom.mapValue_apply]
    rw [map_mul, map_inv, h, h, one_mul, inv_one]
  -- As `n` is central, it is a homomorphism.
  have hcomul : AlgHom.mapValue (Bialgebra.comulAlgHom k B) n =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft n *
        AlgHom.mapValue Algebra.TensorProduct.includeRight n := by
    rw [BialgHom.mapValue_comulAlgHom_mul_inv, ← (hc.commute_mapValue _ _).eq,
      mul_inv_cancel_right]
  let ν : Q →ₐc[k] B := .ofAlgHom n.ofConv
    (WithConv.toConv_injective (by
      rw [Bialgebra.toConv_counitAlgHom, ← hcounit, AlgHom.mapValue_apply]))
    (WithConv.toConv_injective (by
      rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight]
      simpa only [AlgHom.mapValue_apply] using hcomul.symm))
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

/-- Let `π` represent the quotient of `G` by the identity component of a closed subgroup `N`. The
map from the coordinate algebra of the image of `N` to that of `N` is injective. -/
private theorem quotientMap_comap_injective {G Q : _root_.CommHopfAlgCat.{u} k} (K : HopfIdeal k G)
    (π : Q ⟶ G) (h : (K.comap π.hom).map π.hom ≤ K) :
    Function.Injective (CommHopfAlgCat.quotientMap (K.comap π.hom) K π h).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective Q _ y
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff Q _ x).mpr (HopfIdeal.mem_comap.mpr
    ((CommHopfAlgCat.mkQuotient_eq_zero_iff G K _).mp
      ((CommHopfAlgCat.quotientMap_mk _ K π h x).symm.trans hy)))

/-- The image of a closed subgroup `N` in the quotient by its identity component is finite: it is
the group of connected components of `N`. -/
private theorem moduleFinite_quotient_comap {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    {K : HopfIdeal k G} {Q : _root_.CommHopfAlgCat.{u} k} (π : Q ⟶ G.obj)
    (hker : CommHopfAlgCat.kernelHopfIdeal π = K.identityComponent) :
    Module.Finite k (CommHopfAlgCat.quotient Q (K.comap π.hom)) := by
  have hle : (K.comap π.hom).map π.hom ≤ K :=
    HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp hx
  let j := CommHopfAlgCat.quotientMap (K.comap π.hom) K π hle
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k)
    (H := FiniteTypeCommHopfAlgCat.quotient G K)
  have := FiniteTypeCommHopfAlgCat.moduleFinite_coinvariants_of_le_identityComponentHopfIdeal
    (FiniteTypeCommHopfAlgCat.quotient G K) I le_rfl
  have hrange (y) : j.hom y ∈ I.coinvariants := by
    obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective Q _ y
    have hjx : j.hom ((CommHopfAlgCat.mkQuotient Q (K.comap π.hom)).hom x) =
        (CommHopfAlgCat.mkQuotient G.obj K).hom (π.hom x) :=
      CommHopfAlgCat.quotientMap_mk _ K π hle x
    rw [hjx]
    refine (HopfIdeal.forall_hom_mem_coinvariants_iff
      (π ≫ CommHopfAlgCat.mkQuotient G.obj K)).mpr ?_ x
    rw [CommHopfAlgCat.kernelHopfIdeal_comp, hker, HopfIdeal.map_le_iff]
    exact fun x hx ↦ (HopfIdeal.mem_identityComponent K x).mp hx
  exact Module.Finite.of_injective
    (LinearMap.codRestrict (Subalgebra.toSubmodule I.coinvariants) j.hom.toLinearMap hrange)
    fun a b hab ↦ quotientMap_comap_injective K π hle congr(($hab).val)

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
  have hle : F.map π.hom ≤ K := HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp hx
  have hj := quotientMap_comap_injective K π hle
  have : IsReduced (CommHopfAlgCat.quotient Q F) := isReduced_of_injective _ hj
  have : Module.Finite k (CommHopfAlgCat.quotient Q F) := moduleFinite_quotient_comap π hker
  have hFU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient Q F) := hU.of_injective _ hj
  have : ConnectedSpace (PrimeSpectrum Q) :=
    RingHom.connectedSpace_primeSpectrum_of_injective (π.hom : Q →+* G) hπ
  -- A finite reduced normal subgroup of a connected group is central.
  have hcent : F.IsCentral := hF.isCentral_of_finite_of_isReduced_of_connectedSpace
  have hcomp := BialgHom.mapDomain_toConv_toAlgHom (H₃ := B) π.hom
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

section Step

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k G}

/-- Let `x : N → 𝔾ₐ` be a homomorphism on which `G` acts through `χ`. The value of `x` on the
crossed homomorphism `u s⁻¹` is a coboundary. -/
private theorem exists_apply_mul_inv_eq_smul (hI : I.IsNormal) {f : G} {χ : GroupLike k G}
    (hprim : Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient G.obj I).hom f))
    (hweight : HopfIdeal.HasWeight I f χ)
    {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B)) :
    ∃ β : k, (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹).ofConv f = β • (1 - s χ) := by
  have hl := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G.obj I
    (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) h
  have hr := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G.obj I
    (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) h
  let S := AlgHom.mapValue (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B)
    (toConv s.toAlgHom)
  have hc := (CommHopfAlgCat.quotientPointsSubgroup_normal G.obj I hI _).conj_mem _ hr S
  -- At the universal pair of points, the crossed homomorphism identity for `u s⁻¹` reads
  -- `Δ x = x ⊗ 1 + s χ ⊗ x`, for the value `x` of `f` at `u s⁻¹`.
  have hcomul : Coalgebra.comul (R := k) ((toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹).ofConv f) =
      (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹).ofConv f ⊗ₜ[k] (1 : GroupLike k B).val +
        s χ ⊗ₜ[k] (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹).ofConv f := by
    have h := congr(($(BialgHom.mapValue_comulAlgHom_mul_inv u s)).ofConv f)
    rw [HopfIdeal.convMul_apply_of_isPrimitiveElem hprim hl hc, hweight.conj_apply S hr] at h
    simp only [S, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, BialgHom.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one] at h
    rw [h, GroupLike.val_one]
  obtain ⟨β, hβ⟩ :=
    Subcoalgebra.exists_eq_smul_sub_of_groupLikeSetSpan_eq_top_of_comul_eq_tmul_add_tmul hB
      1 hcomul
  exact ⟨β, by rw [hβ, GroupLike.val_one]⟩

/-- Let `x : N → 𝔾ₐ` be a homomorphism with nonzero differential, for a smooth connected unipotent
normal subgroup `N` of `G`, and suppose that the kernel of `x` is normal in `G`. The kernel is
reduced and unipotent, and its identity component is again a smooth connected unipotent normal
subgroup of `G`. -/
private theorem isUnipotentRadicalCandidate_identityComponent_ker [IsAlgClosed k] [IsReduced G]
    (hI : HopfIdeal.IsUnipotentRadicalCandidate G I) {f : G}
    (hprim : Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient G.obj I).hom f))
    (hcot : TauCeti.Bialgebra.cotangentMap k (CommHopfAlgCat.quotient G.obj I)
      ((CommHopfAlgCat.mkQuotient G.obj I).hom f) ≠ 0)
    {K : HopfIdeal k G} (hK : K = (HopfIdeal.ofPrimitive hprim).comapOfSurjective
      (CommHopfAlgCat.mkQuotient G.obj I).hom (CommHopfAlgCat.mkQuotient_surjective G.obj I))
    (hKn : K.IsNormal) (hIK : I ≤ K) :
    IsReduced (FiniteTypeCommHopfAlgCat.quotient G K) ∧
      unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj K) ∧
      HopfIdeal.IsUnipotentRadicalCandidate G K.identityComponent := by
  have hquot {J : HopfIdeal k G} (hJ : I ≤ J)
      (hs : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G J)) :
      smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G J) :=
    smoothUnipotentCommHopfAlgProperty_of_surjective k
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe G hJ)
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective G hJ)
      ((geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mpr
        ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hI.smoothUnipotent).2) hs
  have hKsm : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G K) := by
    subst hK
    have := hI.isDomain
    have := hI.smooth
    have : Algebra.FiniteType k (CommHopfAlgCat.quotient G.obj I) :=
      (FiniteTypeCommHopfAlgCat.quotient G I).property
    have := hprim.smooth_quotient_ofPrimitive hcot
    let e := _root_.CommHopfAlgCat.ofIso
      ((CommHopfAlgCat.mkQuotient G.obj I).quotientIsoOfSurjective
        (CommHopfAlgCat.mkQuotient_surjective G.obj I) (HopfIdeal.ofPrimitive hprim))
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofClass e).symm
  have hKred : IsReduced (FiniteTypeCommHopfAlgCat.quotient G K) := isReduced_of_smooth k _
  exact ⟨hKred,
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp (hquot hIK hKsm)).2,
    .mk hKn.identityComponent K.geometricallyConnected_identityComponent
      (hquot (hIK.trans (HopfIdeal.le_identityComponent K)) K.smooth_identityComponent)⟩

/-- Let `x : N → 𝔾ₐ` be a homomorphism on which `G` acts through `χ`, and let `x (u s⁻¹)` be the
coboundary of `β`. If `y` is a rational point of `N` with `x y = -β`, then `x` vanishes on
`(y u y⁻¹) s⁻¹`. -/
private theorem conj_mul_inv_mem_and_apply_eq_zero (hI : I.IsNormal) {f : G} {χ : GroupLike k G}
    (hprim : Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient G.obj I).hom f))
    (hweight : HopfIdeal.HasWeight I f χ)
    {B : Type u} [CommRing B] [HopfAlgebra k B] (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B)) {β : k}
    (hβ : (toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹).ofConv f = β • (1 - s χ))
    {y : WithConv (G →ₐ[k] k)}
    (hy : y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k))
    (hyf : y.ofConv f = -β) :
    let z := toConv (u.comp (HopfAlgebra.pointConjugationBialgEquiv y).toBialgHom).toAlgHom *
      (toConv s.toAlgHom)⁻¹
    z ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B) ∧ z.ofConv f = 0 := by
  intro z
  let Y : WithConv (G →ₐ[k] B) := AlgHom.mapValue (Algebra.ofId k B) y
  let S : WithConv (G →ₐ[k] B) := toConv s.toAlgHom
  have hY : Y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k B) :=
    CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G.obj I (Algebra.ofId k B) hy
  have hYf : Y.ofConv f = -algebraMap k B β := by
    simp [Y, AlgHom.mapValue_apply, hyf, Algebra.ofId_apply]
  have hc := (CommHopfAlgCat.quotientPointsSubgroup_normal G.obj I hI (CommAlgCat.of k B)).conj_mem
    Y⁻¹ (inv_mem hY) S
  have hz : z = Y * (toConv u.toAlgHom * S⁻¹) * (S * Y⁻¹ * S⁻¹) := by
    simp only [z, HopfAlgebra.toConv_comp_pointConjugationBialgEquiv, Y, S]
    group
  have hYn := mul_mem hY h
  rw [hz]
  refine ⟨mul_mem hYn hc, ?_⟩
  rw [HopfIdeal.convMul_apply_of_isPrimitiveElem hprim hYn hc,
    HopfIdeal.convMul_apply_of_isPrimitiveElem hprim hY h,
    hweight.conj_apply S (inv_mem hY),
    HopfIdeal.convInv_apply_of_isPrimitiveElem hprim hY, hYf, hβ]
  simp only [S, Algebra.smul_def, BialgHom.coe_toAlgHom]
  ring

/-- One step of the induction in `exists_conj_eq_of_mul_inv_mem_quotientPointsSubgroup`: after
conjugation by a point of `N`, the homomorphisms `u` and `s` agree modulo a smaller subgroup. -/
private theorem exists_lt_mul_inv_mem [IsAlgClosed k] [IsReduced G]
    [ConnectedSpace (PrimeSpectrum G)] [Group.IsSolvable (WithConv (G →ₐ[k] k))]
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
  have := hI.connectedSpace
  have := hI.isReduced
  have := hI.isDomain
  have : Algebra.FiniteType k (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  obtain ⟨f, χ, hprim, hcot, hweight⟩ :=
    HopfIdeal.exists_isPrimitiveElem_cotangentMap_ne_zero_hasWeight hI.isNormal hI.unipotent hne
  have hf0 : (CommHopfAlgCat.mkQuotient G.obj I).hom f ≠ 0 := fun h0 ↦
    hcot (by rw [h0, map_zero])
  -- A rational point `y` of `N` at which `f` takes the value prescribed by the coboundary.
  obtain ⟨β, hβ⟩ := exists_apply_mul_inv_eq_smul hI.isNormal hprim hweight hB u s h
  obtain ⟨y₀, hy₀⟩ := hprim.exists_ofConv_eq hf0 (-β)
  let y : WithConv (G →ₐ[k] k) := CommHopfAlgCat.quotientPointsHom G.obj I (CommAlgCat.of k k) y₀
  have hy : y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k) := ⟨y₀, rfl⟩
  have hyf : y.ofConv f = -β :=
    (CommHopfAlgCat.quotientPointsHom_apply_apply G.obj I (CommAlgCat.of k k) y₀ f).trans hy₀
  -- The kernel `K` of `f` on `N`, and its identity component.
  let K : HopfIdeal k G := (HopfIdeal.ofPrimitive hprim).comapOfSurjective
    (CommHopfAlgCat.mkQuotient G.obj I).hom (CommHopfAlgCat.mkQuotient_surjective G.obj I)
  have hIK : I ≤ K := CommHopfAlgCat.le_comapOfSurjective_mkQuotient _
  have hfK : f ∈ K := HopfIdeal.mem_comapOfSurjective.mpr (HopfIdeal.self_mem_ofPrimitive hprim)
  have hKn : K.IsNormal := hI.isNormal.comapOfSurjective_ofPrimitive hprim hweight
  obtain ⟨hKred, hKU, hM⟩ :=
    isUnipotentRadicalCandidate_identityComponent_ker hI hprim hcot rfl hKn hIK
  have hKM := HopfIdeal.le_identityComponent K
  refine ⟨K.identityComponent, lt_of_le_not_ge (hIK.trans hKM) fun hle ↦
    hf0 ((CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj I f).mpr (hle (hKM hfK))), hM, y, hy, ?_⟩
  exact mul_inv_mem_quotientPointsSubgroup_identityComponent hKn hKU hB _ s
    ((HopfIdeal.mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff hprim
      (CommAlgCat.of k B) _).mpr
        (conj_mul_inv_mem_and_apply_eq_zero hI.isNormal hprim hweight u s h hβ hy hyf))

end Step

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
  rw [HopfAlgebra.toConv_comp_pointConjugationBialgEquiv, mul_inv_eq_iff_eq_mul,
    ← eq_inv_mul_iff_mul_eq] at hzeq
  rw [hzeq, map_mul, map_inv]
  group

/-- Two homomorphisms with the same composite with a homomorphism `ι` have the same image under the
map on points given by `ι`. -/
private theorem mapDomain_eq_of_comp_eq {G Q B : _root_.CommHopfAlgCat.{u} k} (ι : Q ⟶ G)
    {u s : G ⟶ B} (h : ι ≫ u = ι ≫ s) :
    BialgHom.mapDomain ι.hom (toConv u.hom.toAlgHom) =
      BialgHom.mapDomain ι.hom (toConv s.hom.toAlgHom) := by
  rw [BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv_toAlgHom,
    ← _root_.CommHopfAlgCat.hom_comp, ← _root_.CommHopfAlgCat.hom_comp, h]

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
      exact (CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff ι).mpr
        (mapDomain_eq_of_comp_eq ι hιs.symm))
  refine ⟨y, hy, fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J' x).mp ?_⟩
  rw [← HopfAlgebra.comp_pointConjugationAlgHom] at h
  refine congr(($h).ofConv x).trans ?_
  have hx0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J _).mpr (HopfIdeal.mem_conjugate.mp hx)
  exact (congrArg (inv (ι ≫ CommHopfAlgCat.mkQuotient G.obj J) ≫ ι ≫ u).hom hx0).trans (map_zero _)

end FiniteTypeCommHopfAlgCat

end TauCeti
