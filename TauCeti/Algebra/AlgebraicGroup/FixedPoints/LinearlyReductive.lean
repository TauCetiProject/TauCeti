/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Injective
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Splitting
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Orbit
import TauCeti.GroupTheory.CrossedCocycle.Corepresentable
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.FixedPoints.CrossedCocycle

/-!
# Reductivity of fixed points with an affine quotient

`isLinearlyReductive_fixedPoints_of_faithfullyFlat` gives linear reductivity of the
fixed subgroup of a family of endomorphisms of a linearly reductive affine group of
finite type over a field. The coordinate algebra must be faithfully flat over the
fixed subgroup's coinvariants, with injective canonical map.

`reductive_identityComponent_fixedPoints` proves reductivity of the fixed identity
component for a smooth linearly reductive group of finite type over an algebraically
closed field and a finite group action of invertible order. This covers connected
reductive groups in characteristic zero. In positive characteristic linear reductivity
requires a toral identity component. The general case in positive characteristic remains open.

## References

* G. Prasad and J.-K. Yu, *On finite group actions on reductive groups and buildings*,
  Invent. Math. 147 (2002), Theorem 2.1.
* E. Cline, B. Parshall and L. Scott, *Induced modules and affine quotients*,
  Math. Ann. 230 (1977), Proposition 2.1 and Theorem 4.3.
-/

public section

open CategoryTheory TauCeti.Comodule TauCeti.ComoduleCat
open scoped TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u w

variable {k : Type u} [Field k]

/-- For a linearly reductive finite-type affine group over a field, the fixed subgroup
of a family of endomorphisms is linearly reductive if the coordinate algebra is faithfully
flat over the coinvariants of the fixed subgroup and the canonical map is injective. -/
theorem isLinearlyReductive_fixedPoints_of_faithfullyFlat
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι : Type w} (f : ι → (H ⟶ H))
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (hflat : (fixedPointsHopfIdeal f).coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective (fixedPointsHopfIdeal f).canonicalMap) :
    Coalgebra.IsLinearlyReductive.{u, u, u} k (fixedPoints f) := by
  let I := fixedPointsHopfIdeal f
  let Q := H ⧸ I.toIdeal
  let π := (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).toCoalgHom
  let : Comodule k H k := Comodule.trivial
  let V := ComoduleCat.of k H k
  let : CategoryTheory.Injective V := injective_of_isLinearlyReductive hH V
  let : (corestrict.{u, u, u, u} π).PreservesInjectiveObjects :=
    I.preservesInjectiveObjects_corestrict hflat hcan
  let : Comodule k Q k := Comodule.Corestrict π
  have hV : CategoryTheory.Injective (ComoduleCat.of k Q k) := by
    simpa only [corestrict_obj] using
      (inferInstance : CategoryTheory.Injective ((corestrict π).obj V))
  have htriv (x : k) : coact (R := k) (C := Q) x = x ⊗ₜ[k] (1 : Q) := by
    simp [π]
  let i := ComoduleCat.ofHom (R := k) (C := Q) (Comodule.Hom.ofFixed
    (fixedSubcomodule_eq_top_iff.mpr htriv) (Algebra.linearMap k Q)
    (fun x ↦ by simp [mem_fixedSubcomodule, instSelf_coact, Algebra.linearMap_apply]))
  have hi (x : k) : i x = algebraMap k Q x := by
    unfold i
    rw [ComoduleCat.ofHom_apply]
    exact Comodule.Hom.ofFixed_apply _ _ _ x
  let : Mono i := ConcreteCategory.mono_of_injective i (by
    intro x y hxy
    rw [hi, hi] at hxy
    simpa only [Bialgebra.counit_algebraMap] using
      congrArg (CoalgebraStruct.counit (R := k) (A := Q)) hxy)
  obtain ⟨r, hr⟩ := CategoryTheory.Injective.factors (𝟙 (ComoduleCat.of k Q k)) i
  have hr1 : r 1 = 1 := by
    have he := congrArg (fun g ↦ g 1) hr
    rw [ComoduleCat.comp_apply, ComoduleCat.id_apply, hi, map_one] at he
    exact he
  have hright : r.toLinearMap.IsRightInvariantIntegral := by
    apply LinearMap.isRightInvariantIntegral_iff.mpr
    intro x
    have eq := r.map_coact_apply x
    rw [instSelf_coact, htriv] at eq
    simpa [LinearMap.rTensor] using congrArg (TensorProduct.lid k Q) eq
  exact Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mpr
    ⟨r.toLinearMap, LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
      (hright.isLeftInvariantIntegral hr1), hr1⟩

section Orbit

open TauCeti.CommHopfAlgCat WithConv PrimeSpectrum CategoryTheory.Functor.CorepresentableBy

variable {G : _root_.CommHopfAlgCat.{u} k} {Γ : Type w} [Group Γ]
  {ρ : Γ →* Aut G} {A : CommAlgCat.{u} k}

/-- Two points send the trivial cocycle to the same point precisely when their ratio
belongs to the fixed subgroup. -/
private theorem orbit_fibre_iff
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A) {S : CommAlgCat.{u} k}
    (g h : WithConv (G →ₐ[k] S)) :
    g.ofConv.comp (crossedCocycleOrbitHom e 1) = h.ofConv.comp (crossedCocycleOrbitHom e 1) ↔
      g⁻¹ * h ∈ quotientPointsSubgroup G
        (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom) S := by
  have hs := range_mapDomain_mkFixedPoints_cocycleTwist ρ 1 S
  rw [cocycleTwist_one] at hs
  have he : quotientPointsSubgroup G
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom) S =
      MulAction.stabilizer (WithConv (G →ₐ[k] S)) (mapCocycle (ρ := ρ) 1 S) := hs
  rw [he, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
    comp_crossedCocycleOrbitHom e, comp_crossedCocycleOrbitHom e]
  exact ⟨fun hgh ↦ ((e.homEquiv (Y := .of k S)).symm.injective
    (CommAlgCat.hom_ext hgh)).symm, fun hgh ↦
    congrArg (fun c ↦ ((e.homEquiv (Y := .of k S)).symm c).hom) hgh.symm⟩

/-- Functions pulled back from the trivial orbit are fixed under right translation. -/
private theorem orbit_range_le_coinvariants
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A) :
    (crossedCocycleOrbitHom e 1).range ≤
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants := by
  rintro _ ⟨a, rfl⟩
  apply HopfIdeal.mem_coinvariants_iff_forall_mul.mpr
  intro S g n hn
  have he := (orbit_fibre_iff e (S := S) g (g * n)).mpr (by rwa [inv_mul_cancel_left])
  exact (AlgHom.congr_fun he a).symm

/-- The fibre of the trivial orbit map over the identity coset cuts out the fixed subgroup,
so the canonical map for the fixed subgroup is injective. -/
private theorem orbit_canonicalMap_injective
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A) :
    Function.Injective
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).canonicalMap := by
  let I := CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom
  let J := Ideal.span {x : G | x ∈ I.coinvariants ∧ Coalgebra.counit (R := k) x = 0}
  let S := CommAlgCat.of k (G ⧸ J)
  let q : WithConv (G →ₐ[k] S) := toConv (Ideal.Quotient.mkₐ k J)
  have hq : q ∈ quotientPointsSubgroup G I S := by
    have h := (orbit_fibre_iff e (S := S) 1 q).mp (by
      ext a
      let x := crossedCocycleOrbitHom e 1 a
      have hx : x ∈ I.coinvariants := orbit_range_le_coinvariants e ⟨a, rfl⟩
      have hz : x - algebraMap k G (Coalgebra.counit (R := k) x) ∈ J :=
        Ideal.subset_span ⟨I.coinvariants.sub_mem hx (I.coinvariants.algebraMap_mem _),
          by rw [map_sub, Bialgebra.counit_algebraMap, sub_self]⟩
      have hm := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hz
      rw [map_sub, sub_eq_zero] at hm
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.convOne_apply]
      exact (((Ideal.Quotient.mkₐ k J).commutes _).symm.trans hm.symm))
    simpa only [inv_one, one_mul] using h
  rw [HopfIdeal.canonicalMap_injective_iff_toIdeal_eq_span_coinvariants_counit_eq_zero]
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (HopfIdeal.span_coinvariants_counit_eq_zero_le I)
  exact (mem_quotientPointsSubgroup_iff G I S q).mp hq x (HopfIdeal.mem_toIdeal.mp hx)

/-- If the trivial orbit map is faithfully flat onto its image, its image ring consists
of exactly the coinvariants of the fixed subgroup. -/
private theorem orbit_range_eq_coinvariants
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A)
    (hf : (crossedCocycleOrbitHom e 1).range.val.toRingHom.FaithfullyFlat) :
    (crossedCocycleOrbitHom e 1).range =
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants := by
  let f := crossedCocycleOrbitHom e 1
  let B := f.range
  have : Module.FaithfullyFlat B G := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  let S := CommAlgCat.of k (G ⊗[B] G)
  let g : WithConv (G →ₐ[k] S) := toConv Algebra.TensorProduct.includeLeft
  let h : WithConv (G →ₐ[k] S) :=
    toConv ((Algebra.TensorProduct.includeRight : G →ₐ[B] G ⊗[B] G).restrictScalars k)
  have he := (Algebra.IsEffective.of_faithfullyFlat B G).eqLocus_includeLeft_includeRight
  have hn := (orbit_fibre_iff e (S := S) g h).mp (by
    apply AlgHom.ext
    intro a
    exact RingHom.mem_eqLocus.mp (he.symm.subset ⟨⟨f a, a, rfl⟩, rfl⟩))
  refine le_antisymm (orbit_range_le_coinvariants e) fun x hx ↦ ?_
  have hx' := HopfIdeal.ofConv_mul_apply_of_mem_coinvariants hx g hn
  rw [mul_inv_cancel_left] at hx'
  obtain ⟨b, hb⟩ := he.subset (RingHom.mem_eqLocus.mpr hx'.symm)
  exact hb ▸ b.property


/-- Over an algebraically closed field the trivial orbit map of a smooth affine group
is faithfully flat onto its image when the acting group has invertible order. -/
private theorem faithfullyFlat_orbit_range
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A) [IsAlgClosed k] [Algebra.Smooth k G]
    (hΓ : IsUnit (Nat.card Γ : k)) :
    (crossedCocycleOrbitHom e 1).range.val.toRingHom.FaithfullyFlat := by
  let f := crossedCocycleOrbitHom e 1
  let U : TopologicalSpace.Clopens (PrimeSpectrum A) :=
    ⟨Set.range (comap (f : A →+* G)), e.isClopen_range_comap_crossedCocycleOrbitHom hΓ.ne_zero 1⟩
  let a := isIdempotentElemEquivClopens.symm U
  have ha : Set.range (comap (f : A →+* G)) = basicOpen a.val :=
    congrArg (fun V : TopologicalSpace.Opens (PrimeSpectrum A) ↦ SetLike.coe V)
      (basicOpen_isIdempotentElemEquivClopens_symm U).symm
  let B := Localization.Away a.val
  let l : B →+* G := IsLocalization.Away.lift a.val
    ((range_comap_subset_basicOpen_iff _ a.val).mp ha.subset)
  have hl : l.FaithfullyFlat := e.faithfullyFlat_lift_crossedCocycleOrbitHom hΓ 1 ha B
  have hl' (x : A) : l (algebraMap A B x) = f x := IsLocalization.Away.lift_eq _ _ _
  let p : B →+* f.range := l.codRestrict f.range fun b ↦ by
    obtain ⟨x, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
      (S := B) a.val a.property b
    exact ⟨x, (hl' x).symm⟩
  have hp : Function.Bijective p := by
    refine ⟨fun _ _ h ↦ hl.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨algebraMap A B x, Subtype.ext (hl' x)⟩
  let i := RingEquiv.ofBijective p hp
  have hi : i.symm.toRingHom.FaithfullyFlat := .of_bijective i.symm.bijective
  have he : f.range.val.toRingHom = l.comp i.symm.toRingHom := by
    ext x
    exact congrArg Subtype.val (i.apply_symm_apply x).symm
  rw [he]
  exact hi.comp hl

end Orbit

/-- A finite group of invertible order acting on a smooth linearly reductive affine group
of finite type over an algebraically closed field has reductive fixed identity component.
This covers connected reductive groups in characteristic zero. In positive characteristic
linear reductivity requires a toral identity component, leaving the general case open. -/
theorem reductive_identityComponent_fixedPoints
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsAlgClosed k]
    (hH : smoothCommHopfAlgProperty k H.obj) (hL : linearlyReductiveCommHopfAlgProperty k H.obj)
    {Θ : Type w} [Group Θ] [_root_.Finite Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k)) :
    reductiveCommHopfAlgProperty k (identityComponent (fixedPoints fun θ ↦ (ρ θ).asIso.hom)) := by
  let σ := ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k)
    (_root_.CommHopfAlgCat.{u} k)).mapAut H).comp ρ
  have : Algebra.Smooth k H.obj := (smoothCommHopfAlgProperty_iff _).mp hH
  let e := crossedCocycleFunctor.corepresentableByCoequalizer
    (HopfAlgebra.pointsFunctor (R := k) (H := H.obj))
    (fun S ↦ CommHopfAlgCat.pointsAction σ S)
    (fun _ _ f γ x ↦ CommHopfAlgCat.mapValue_pointsAction σ f.hom γ x)
    (HopfAlgebra.pointsCorepresentableBy (R := k) H.obj)
  have hf := faithfullyFlat_orbit_range e hΘ
  rw [orbit_range_eq_coinvariants e hf] at hf
  let := isReduced_of_smoothCommHopfAlgProperty (smoothCommHopfAlgProperty_fixedPoints H hH ρ hΘ)
  have hfix := isLinearlyReductive_fixedPoints_of_faithfullyFlat (fun θ ↦ (ρ θ).asIso.hom)
    ((linearlyReductiveCommHopfAlgProperty_iff _ _).mp hL) hf (orbit_canonicalMap_injective e)
  exact ((linearlyReductiveCommHopfAlgProperty_iff _ _).mpr hfix).reductive_identityComponent

end TauCeti.FiniteTypeCommHopfAlgCat
