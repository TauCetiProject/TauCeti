/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Idele
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice
import TauCeti.FieldTheory.FunctionField.Place.PrincipalLattice
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Local lattices of line bundles

A local generator spans the lattice of the line bundle. In any fixed identification
of the generic fiber with the function field, its coordinate agrees with the rational
function of the generator up to a single scalar independent of the point. The divisor
of this scalar has degree zero, so the orders of the lattice generators compute the
degree of the line bundle with a minus sign.
-/

public section

open CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry
namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry Scheme.Modules
universe u

section
variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)
    {U V : X.Opens} (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ E.obj.over U)
    (hU : Dense (U : Set X))

/-- A rank-one trivialization supplies a generator of every lattice on its domain. -/
theorem localLattice_eq_span_trivializationGenerator [Nonempty U] {x : X} (hx : x ∈ U) :
    E.localLattice x = Submodule.span (X.stalkSubring x)
        {E.sectionsToGenericFiber U (trivializationGenerator E.obj e)} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr
    (E.sectionsToGenericFiber_mem_localLattice hx _))
  intro v hv
  obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff x v).mp hv
  obtain ⟨W, hW, hxW, s, hs⟩ := E.obj.presheaf.exists_le_germ_eq_family (fun _ : Unit ↦ m) hx
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator E.obj e (homOfLE hW) (s ())
  rw [← hs (), stalkToGenericFiber_germ, hr, map_smulₛₗ, sectionsToGenericFiber_restrict]
  refine Submodule.mem_span_singleton.mpr ⟨X.stalkSubringEquiv x (X.presheaf.germ W x hxW r), ?_⟩
  rw [Subring.smul_def, X.coe_stalkSubringEquiv_germ hxW r]

/-- Cross multiplication compares rational functions with generic values of sections. -/
theorem rationalFunction_smul_sectionsToGenericFiber [Nonempty U] [Nonempty V]
    (s : Γ(E.obj, V)) :
    rationalFunction E.obj e hU V s • E.sectionsToGenericFiber U (trivializationGenerator E.obj e) =
      rationalFunction E.obj e hU U (trivializationGenerator E.obj e) •
        E.sectionsToGenericFiber V s := by
  have : Nonempty (V ⊓ U : X.Opens) := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp ‹_›))
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  let j : V ⊓ U ⟶ U := homOfLE inf_le_right
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator E.obj e j
    (E.obj.presheaf.map i.op s)
  rw [← rationalFunction_map E.obj e hU i s, ← sectionsToGenericFiber_restrict E i s,
    hr, rationalFunction_smul, rationalFunction_map, map_smulₛₗ, sectionsToGenericFiber_restrict,
    mul_comm, mul_smul]

/-- Any generic coordinate differs from the rational function by a fixed scalar. -/
theorem exists_mul_rationalFunction
    (p : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] X.functionField) :
    ∃ c : X.functionFieldˣ, ∀ (V : X.Opens) [Nonempty V] (s : Γ(E.obj, V)),
      p (E.sectionsToGenericFiber V s) =
        (c : X.functionField) * rationalFunction E.obj e hU V s := by
  have : Nonempty U := Opens.nonempty_coeSort.mpr hU.nonempty
  let t := trivializationGenerator E.obj e
  have ht : p (E.sectionsToGenericFiber U t) ≠ 0 :=
    p.map_ne_zero_iff.mpr ((map_ne_zero_iff _ (E.sectionsToGenericFiber_injective U)).mpr
      (trivializationGenerator_ne_zero E.obj e))
  refine ⟨Units.mk0 _ ht / trivializationGeneratorRationalUnit E.obj e hU e, ?_⟩
  intro V _ s
  rw [Units.val_div_eq_div_val, Units.val_mk0, coe_trivializationGeneratorRationalUnit,
    div_mul_eq_mul_div,
    eq_div_iff (isUnit_rationalFunction_trivializationGenerator E.obj e hU e).ne_zero]
  have h := congrArg p (E.rationalFunction_smul_sectionsToGenericFiber e hU s)
  rw [_root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul] at h
  linear_combination -h

/-- A common scalar converts every local generator to the chosen generic coordinate. -/
theorem exists_map_localLattice_eq_span
    (p : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] X.functionField) :
    ∃ c : X.functionFieldˣ, ∀ (V : X.Opens) [Nonempty V]
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ E.obj.over V) (x : X), x ∈ V →
      (E.localLattice x).map (p.toLinearMap.restrictScalars (X.stalkSubring x)) =
        Submodule.span (X.stalkSubring x)
          {(c : X.functionField) * (trivializationGeneratorRationalUnit E.obj e hU t : _)} := by
  obtain ⟨c, hc⟩ := E.exists_mul_rationalFunction e hU p
  refine ⟨c,fun V _ t x hx ↦ ?_⟩
  rw [E.localLattice_eq_span_trivializationGenerator t hx, Submodule.map_span, Set.image_singleton,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, hc,
    coe_trivializationGeneratorRationalUnit]

end

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  (E : FiniteLocallyFreeSheaf X)

/-- The valuation ring of the place at a DVR point is the image of its stalk. -/
theorem _root_.AlgebraicGeometry.Scheme.toPlace_integers_toSubring_eq_stalkSubring
    (X : Scheme.{u}) [IsIntegral X] [X.Over (Spec (.of k))]
    (y : X) [IsDiscreteValuationRing (X.presheaf.stalk y)] :
    (X.toPlace (k := k) (y : X)).integers.toSubring = X.stalkSubring y :=
  SetLike.ext fun z ↦ (X.mem_toPlace_integers_iff_exists_stalk (k := k) (y : X) z).trans
    (Scheme.mem_stalkSubring_iff (y : X) z).symm

/-- A divisor of orders of generators of the local lattices in one generic coordinate
has degree opposite to the Euler degree of the line bundle. -/
theorem eulerDegree_eq_neg_degree_of_localLattice (hE : SheafOfModules.isInvertible X E.obj)
    (p : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] X.functionField)
    (D : Divisor k X.functionField)
    (hD : ∀ y : CodimensionOnePoint X, ∃ a : X.functionFieldˣ,
      (E.localLattice y).map (p.toLinearMap.restrictScalars (X.stalkSubring y)) =
        Submodule.span (X.stalkSubring y) {(a : X.functionField)} ∧
      D.coeff (X.toPlace (k := k) (y : X)) = (X.toPlace (k := k) (y : X)).ord a) :
    InvertibleSheaf.eulerDegree k (X := X) ⟨E.obj, hE⟩ = -Divisor.degree D := by
  let L : InvertibleSheaf X := ⟨E.obj, hE⟩
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨W, _, hw, ⟨t⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization L.obj
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  obtain ⟨z, hz⟩ := InvertibleSheaf.exists_isFrameIdele (k := k) L t hw
  obtain ⟨c, hc⟩ := E.exists_map_localLattice_eq_span t hw p
  have hf := Scheme.IsCurveOver.isFunctionField (X := X) (k := k)
  have he : D = Divisor.principal hf c + IdeleGroup.divisor z := by
    refine WeilDivisor.ext fun P ↦ ?_
    obtain ⟨y, rfl⟩ := (CodimensionOnePoint.equivPlace
      (Scheme.IsCurveOver.valuativeCriterion_existence k X)
      (Scheme.IsCurveOver.coheight_le_one (k := k))).surjective P
    obtain ⟨a, ha, ha'⟩ := hD y
    obtain ⟨V, u, hy⟩ := exists_mem_trivialization L.obj (y : X)
    have : Nonempty V := ⟨⟨_, hy⟩⟩
    have hu := hz.coeff_divisor u (y := y) hy
    rw [CodimensionOnePoint.equivPlace_apply, ha', WeilDivisor.coeff_add, Divisor.coeff_principal,
      hu,
      ← Place.ord_mul _ c.ne_zero (trivializationGeneratorRationalUnit L.obj t hw u).ne_zero]
    apply (Place.span_singleton_eq_iff_ord_eq _ a
      (c * trivializationGeneratorRationalUnit L.obj t hw u)).mp
    rw [X.toPlace_integers_toSubring_eq_stalkSubring (y : X)]
    exact ha.symm.trans (hc V u y hy)
  rw [he, map_add, Divisor.degree_principal, zero_add]
  exact hz.eulerDegree_eq_neg_degree_divisor
end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
