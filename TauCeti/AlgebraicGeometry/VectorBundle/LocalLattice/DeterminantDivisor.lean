/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Smith
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus
import TauCeti.AlgebraicGeometry.OrderOfVanishing.LengthIndex

/-!
# Determinant divisors of rational bundle isomorphisms

For a generic isomorphism `g : E_η ≅ F_η`, compare `Fₚ` with `g(Eₚ)` at each codimension-one
point. The signed length index gives a Weil divisor. On a Noetherian integral scheme the
divisors add under composition, and a generic automorphism gives the principal divisor of
its determinant. Hence the class depends only on the two bundles.

If `g` preserves the local lattices, the divisor is effective. In dimension at most one,
vanishing of its degree for weights positive on the support then characterizes extension
to a bundle isomorphism. No normality assumption is needed.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry
variable {X : Scheme.{u}} [IsIntegral X] {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj H)

variable (hg : ∀ p : CodimensionOnePoint X, Set.MapsTo g.hom.hom
    (E.localLattice p) (F.localLattice p))

section

variable [NoetherianSpace X]

/-- The coefficient at `p` is the index of the image of the source lattice in the target.
When the image lies in the target this is the length of the quotient on a Noetherian scheme.
The opposite inclusion gives the negative of the reverse quotient length. -/
noncomputable def determinantDivisor : SchemeWeilDivisor X :=
  Finsupp.ofSupportFinite (fun p : CodimensionOnePoint X ↦
    (F.localLattice p).lengthIndex (modifiedLattice g.symm p)) (by
      refine (finite_setOfPred_map_localLattice_ne g).subset ?_
      intro p hp he
      apply hp
      dsimp only
      rw [modifiedLattice_symm, he, Submodule.lengthIndex_self])

/-- The local index formula for the determinant divisor. -/
@[simp] theorem coeff_determinantDivisor (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (determinantDivisor g) p =
      (F.localLattice p).lengthIndex (modifiedLattice g.symm p) := by
  rw [WeilDivisor.coeff_eq_apply, determinantDivisor, Finsupp.ofSupportFinite_coe]

/-- At a DVR stalk the coefficient of the determinant divisor is the sum of the
local Smith exponents, with negative exponents contributing poles. -/
theorem coeff_determinantDivisor_eq_sum_smithExponents (p : CodimensionOnePoint X)
    [IsDiscreteValuationRing (X.presheaf.stalk (p : X))] :
    WeilDivisor.coeff (determinantDivisor g) p = (smithExponents g p).sum := by
  rw [coeff_determinantDivisor, lengthIndex_modifiedLattice_symm_eq_sum_smithExponents]

@[simp] theorem determinantDivisor_mapIso (φ : E ≅ F) :
    determinantDivisor ((genericFiber X).mapIso φ) = 0 := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor, ← Functor.mapIso_symm, modifiedLattice_mapIso,
    Submodule.lengthIndex_self, WeilDivisor.coeff_zero]

@[simp] theorem determinantDivisor_refl (E : FiniteLocallyFreeSheaf X) :
    determinantDivisor (Iso.refl ((genericFiber X).obj E)) = 0 := by
  apply WeilDivisor.ext
  intro p
  simp only [coeff_determinantDivisor, Iso.refl_symm, modifiedLattice_refl,
    Submodule.lengthIndex_self, WeilDivisor.coeff_zero]

/-- When the forward map preserves the local lattice, the coefficient is the length
of the target lattice modulo the image. As in `Submodule.lengthIndex`, an infinite
length contributes zero under `ENat.toNat`. -/
theorem coeff_determinantDivisor_eq_length (p : CodimensionOnePoint X)
    (hp : Set.MapsTo g.hom.hom (E.localLattice p) (F.localLattice p)) :
    WeilDivisor.coeff (determinantDivisor g) p =
      (Module.length (X.stalkSubring p) (F.localLattice p ⧸
        (modifiedLattice g.symm p).comap (F.localLattice p).subtype)).toNat := by
  rw [coeff_determinantDivisor, Submodule.lengthIndex_of_le
    ((modifiedLattice_symm_le_iff g p).mpr hp)]

/-- If a generic isomorphism extends to a map of bundles, its coefficient is the length of
the stalk of the cokernel. As for `coeff_determinantDivisor_eq_length`, infinite length
contributes zero. -/
theorem coeff_determinantDivisor_eq_length_stalk_cokernel (φ : E ⟶ F)
    (hg : g.hom = (genericFiber X).map φ) (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (determinantDivisor g) p =
      (Module.length (X.presheaf.stalk (p : X))
        ((Limits.cokernel φ.hom).presheaf.stalk p)).toNat := by
  let e := X.stalkSubringEquiv p
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let f := LinearEquiv.ofInjective _ (F.stalkToGenericFiber_injective p)
  rw [coeff_determinantDivisor_eq_length g p (by
        rw [hg]
        exact fun _ hv ↦ genericFiber_map_mem_localLattice φ p hv),
      ← (φ.hom.cokernelStalkLinearEquiv p).length_eq, localLattice_def]
  apply congrArg (fun n : ENat ↦ (n.toNat : ℤ))
  suffices h : (φ.hom.stalkₗ p).range.map f.toLinearMap =
      (modifiedLattice g.symm p).comap (LinearMap.range (F.stalkToGenericFiber p)).subtype by
    let q := Submodule.Quotient.equiv _ _ f h
    exact (LinearMap.length_eq_of_bijective q.toLinearMap q.bijective).symm
  rw [modifiedLattice_symm, hg, localLattice_def]
  ext ⟨v, hv⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofInjective_apply,
    Subtype.ext_iff, LinearMap.restrictScalars_apply, f]
  simp [stalkToGenericFiber_naturality]

include hg in
/-- If the generic map preserves lattices in codimension one, its divisor is effective. -/
theorem determinantDivisor_nonneg : 0 ≤ determinantDivisor g := by
  rw [WeilDivisor.nonneg_iff]
  intro p
  rw [coeff_determinantDivisor_eq_length g p (hg p)]
  exact Int.natCast_nonneg _

-- Transport the two lattices defining the coefficient through the second isomorphism.
private theorem coeff_determinantDivisor_eq_lengthIndex_trans (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (determinantDivisor g) p =
      (modifiedLattice h.symm p).lengthIndex (modifiedLattice (g ≪≫ h).symm p) := by
  have hi : Function.Injective (h.hom.hom.hom.restrictScalars (X.stalkSubring p)) :=
    Function.LeftInverse.injective (g := h.inv.hom) (Iso.hom_inv_id_apply h)
  have he : modifiedLattice (g ≪≫ h).symm p =
      (modifiedLattice g.symm p).map (h.hom.hom.hom.restrictScalars (X.stalkSubring p)) := by
    rw [Iso.trans_symm, modifiedLattice_trans, Iso.symm_inv]
  rw [coeff_determinantDivisor, he, modifiedLattice_symm h, Submodule.lengthIndex_map hi]

@[simp] theorem determinantDivisor_symm :
    determinantDivisor g.symm = -determinantDivisor g := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor_eq_lengthIndex_trans g.symm g, Iso.symm_self_id,
    Iso.refl_symm, modifiedLattice_refl, WeilDivisor.coeff_neg, coeff_determinantDivisor,
    Submodule.neg_lengthIndex]

/-- The coefficient computed in the source generic fiber, with the target lattice
transported back along the isomorphism. -/
theorem coeff_determinantDivisor_eq_lengthIndex (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (determinantDivisor g) p =
      (modifiedLattice g p).lengthIndex (E.localLattice p) := by
  simpa only [determinantDivisor_symm, WeilDivisor.coeff_neg, neg_neg, Iso.symm_symm_eq,
    Submodule.neg_lengthIndex] using congrArg Neg.neg (coeff_determinantDivisor g.symm p)

/-- The determinant divisor of a composite is the sum of the two divisors. -/
@[simp] theorem determinantDivisor_trans
    [∀ p : CodimensionOnePoint X, IsNoetherianRing (X.presheaf.stalk (p : X))] :
    determinantDivisor (g ≪≫ h) = determinantDivisor g + determinantDivisor h := by
  apply WeilDivisor.ext
  intro p
  have := krullDimLE_of_coheight_le p.property.le
  rw [WeilDivisor.coeff_add, coeff_determinantDivisor_eq_lengthIndex_trans g h,
    coeff_determinantDivisor, coeff_determinantDivisor, add_comm]
  exact (Submodule.lengthIndex_add_lengthIndex X.functionField _ _ _).symm

/-- At a point where the forward map preserves the lattice, the determinant coefficient
vanishes exactly when the map identifies the two lattices. -/
theorem coeff_determinantDivisor_eq_zero_iff (p : CodimensionOnePoint X)
    [IsNoetherianRing (X.presheaf.stalk (p : X))]
    (hp : Set.MapsTo g.hom.hom (E.localLattice p) (F.localLattice p)) :
    WeilDivisor.coeff (determinantDivisor g) p = 0 ↔
      (E.localLattice p).map (g.hom.hom.hom.restrictScalars (X.stalkSubring p)) =
        F.localLattice p := by
  have := krullDimLE_of_coheight_le p.property.le
  rw [coeff_determinantDivisor, ← modifiedLattice_symm]
  constructor
  · intro hz
    refine ((modifiedLattice_symm_le_iff g p).mpr hp).eq_of_not_lt fun hlt ↦ ?_
    exact (Submodule.lengthIndex_pos_of_lt X.functionField
      (Submodule.IsLattice.fg X.functionField (F.localLattice p)) hlt).ne' hz
  · intro he
    rw [he, Submodule.lengthIndex_self]

include hg in
/-- A rational isomorphism carrying the source lattices into the target lattices on a
scheme of dimension at most one extends to a unique isomorphism exactly when its
determinant divisor has degree zero for weights positive on its support. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_weightedDegree_eq_zero
    [∀ p : CodimensionOnePoint X, IsNoetherianRing (X.presheaf.stalk (p : X))]
    (hX : ∀ x : X, Order.coheight x ≤ 1) {w : CodimensionOnePoint X → ℤ}
    (hw : ∀ p ∈ (determinantDivisor g).support, 0 < w p) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = g) ↔
      WeilDivisor.weightedDegree w (determinantDivisor g) = 0 := by
  rw [WeilDivisor.weightedDegree_eq_zero_iff_of_pos_on_support
    (determinantDivisor_nonneg g hg) hw]
  constructor
  · rintro ⟨φ, rfl, -⟩
    exact determinantDivisor_mapIso φ
  · intro hd
    rw [existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint hX]
    intro p
    rw [← coeff_determinantDivisor_eq_zero_iff g p (hg p), hd, WeilDivisor.coeff_zero]

end

section Pullback

variable {Y : Scheme.{u}} [IsIntegral Y]

/-- An isomorphism of schemes transports the local lattice and preserves its index
relative to any submodule of the generic fiber. -/
theorem lengthIndex_localLattice_pullback (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y)
    (L : Submodule (X.stalkSubring (e.hom y)) ((genericFiber X).obj E).obj) :
    (((pullback e.hom).obj E).localLattice y).lengthIndex
      (L.map (pullbackGenericSemilinearStalkOfIso e E y)) =
      (E.localLattice (e.hom y)).lengthIndex L := by
  let := RingHomInvPair.of_ringEquiv (Scheme.stalkSubringEquivOfIso e y)
  let := RingHomInvPair.of_ringEquiv (Scheme.stalkSubringEquivOfIso e y).symm
  have hi : Function.Injective (pullbackGenericSemilinearStalkOfIso e E y) := by
    simpa only [Function.Injective, pullbackGenericSemilinearStalkOfIso_apply] using
      pullbackGenericSemilinear_injective e.hom E
  rw [localLattice_pullback_of_iso, Submodule.lengthIndex_map hi]

/-- Determinant divisors commute with pullback along an isomorphism of schemes. -/
@[simp]
theorem determinantDivisor_pullbackGenericIso [NoetherianSpace X] [NoetherianSpace Y] (e : Y ≅ X)
    {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    determinantDivisor (pullbackGenericIso e.hom g) = WeilDivisor.pullback
      (CodimensionOnePoint.isoCongr e).injective (determinantDivisor g) := by
  apply WeilDivisor.ext
  intro p
  rw [WeilDivisor.coeff_pullback, coeff_determinantDivisor, coeff_determinantDivisor,
    CodimensionOnePoint.coe_isoCongr_apply, ← pullbackGenericIso_symm,
    modifiedLattice_pullbackGenericIso,
    lengthIndex_localLattice_pullback]

end Pullback

variable [IsNoetherian X]

/-- A rational automorphism gives the principal divisor of its determinant. -/
theorem determinantDivisor_eq_principalDivisor_det
    (a : (genericFiber X).obj E ≅ (genericFiber X).obj E) :
    determinantDivisor a = (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul (LinearEquiv.det
        ((finiteProjectiveModules _).ι.mapIso a).toLinearEquiv)) := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor, modifiedLattice_symm,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]
  simpa only [Iso.toLinearMap_toLinearEquiv, Functor.mapIso_hom, ObjectProperty.ι_map,
    toMul_ofMul] using p.lengthIndex_map_right_self_eq_ord_det (E.localLattice p)
      ((finiteProjectiveModules _).ι.mapIso a).toLinearEquiv

/-- Replacing the generic identification of two bundles changes the divisor by
a principal divisor, so its class depends only on the bundles. -/
theorem linearlyEquivalent_determinantDivisor
    (k : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent
      (determinantDivisor g) (determinantDivisor k) := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor]
  refine ⟨_, (determinantDivisor_eq_principalDivisor_det (g ≪≫ k.symm)).symm.trans ?_⟩
  rw [determinantDivisor_trans, determinantDivisor_symm, sub_eq_add_neg]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
