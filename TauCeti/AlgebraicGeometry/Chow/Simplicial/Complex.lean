/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Restriction
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.FaceDegeneracyData
import TauCeti.AlgebraicGeometry.Chow.Cubical.Degeneracy
import TauCeti.AlgebraicGeometry.Chow.FlatPullback
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat
import TauCeti.Data.Fin.SuccAbove

/-!
# Bloch's cycle complex

Let `X` be a scheme locally of finite type over a field. The face-admissible cycles on the algebraic
simplices over `X` form a simplicial abelian group `Chow.simplicialCycleModule k X j`, for every
dimension grading `j`:

* the face `∂_i` is the pullback of cycles to the face `t_i = 0`, with intersection multiplicities,
  that is, the intersection with the barycentric coordinate `t_i`;
* the degeneracy `σ_i` is the flat pullback along the projection of simplices merging the vertices
  `i` and `i + 1`.

**Bloch's cycle complex** `Chow.simplicialCycleComplex k X j` is the associated chain complex, with
differential `∑ᵢ (-1)ⁱ ∂_i`. Its homology groups are the higher Chow groups of `X` in dimension
grading `j` and degrees `n ≥ 0` (`Chow.higherChowGroupIso`, in
`TauCeti.AlgebraicGeometry.Chow.Simplicial.HigherChowGroup`); on an equidimensional `X` of dimension
`d` this is the grading by codimension `p = d - j`.

The simplicial identities hold for cycles, not only for cycle classes. For two faces this uses
admissibility: the two equations have no common zero of codimension one on the components of an
admissible cycle, so that the intersections with them commute.

In the coordinate `t_1` on the `1`-simplex, `∂_0` is the fibre at `1` and `∂_1` the fibre at `0`
(`Chow.coe_simplicialFace_zero` and `Chow.coe_simplicialFace_last`), so the differential in degree
one is the fibre at `1` minus the fibre at `0`.

## Main declarations

* `Chow.simplicialFace` and `Chow.simplicialCyclesDegen`: the faces and degeneracies of simplicial
  cycles;
* `Chow.simplicialCyclesDegen_surjective_of_dim_le`: in the top dimension grading every cycle of
  positive simplicial degree is degenerate;
* `Chow.map_simplicialFace`: the pushforward of `∂_i α` to the larger simplex is `t_i · α`;
* `Chow.simplicialFace_single_apply`: the coefficients of a face of an integral closed subscheme `W`
  are orders of vanishing of `t_i` on `W`;
* `Chow.coe_simplicialFace_zero` and `Chow.coe_simplicialFace_last`: the first face is the fibre at
  `1` of the first coordinate, and the last face is the fibre at `0` of the last one;
* `Chow.simplicialCycleModule`: the simplicial abelian group of face-admissible cycles;
* `Chow.simplicialCycleComplex`: Bloch's cycle complex. Its term in degree zero is
  `Chow.simplicialCycles X j 0`, identified with the group of cycles of dimension `j` on `X` by
  `Chow.simplicialCyclesZeroEquiv`;
* `Chow.simplicialCycleComplex_d_eq_zero_of_add_nonpos`: its differential out of degree `n` vanishes
  if `j + n ≤ 0`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Definition 17.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {n : ℕ} [IsLocallyNoetherian X]

/-! ### Degeneracies -/

private lemma pullback_cubeForget_mem_simplicialCycles (i : Fin (n + 1))
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ} (hα : α ∈ simplicialCycles X j n) :
    AlgebraicCycle.pullback (cubeForget X i) α ∈ simplicialCycles X j (n + 1) := by
  refine mem_simplicialCycles_iff.mpr fun y hy ↦ mem_admissibleSimplexPoints_iff.mpr ?_
  have hi : ⇑i.predAboveOrderHom = i.predAbove := funext (Fin.predAboveOrderHom_coe i)
  rw [Nat.cast_add, ← add_assoc]
  refine mem_pointsOfDimension_and_closure_of_mem_support_pullback (cubeForget X i)
    (fun _ hx ↦ by rw [height_eq_height_cubeForget_add_one i hx, Nat.cast_one])
    (fun Z _ hZ h ↦ (hZ.preimage (m := n + 1) i.predAboveOrderHom).mono ?_)
    (fun _ hx ↦ mem_admissibleSimplexPoints_iff.mp (mem_simplicialCycles_iff.mp hα hx)) hy
  rwa [hi, simplexMap_predAbove]

/-- The degeneracy `σ_i` on simplicial cycles: the pullback of a cycle along the projection of
simplices merging the vertices `i` and `i + 1`, which is the coordinate projection
`AlgebraicGeometry.AffineSpace.cubeForget X i`. -/
def simplicialCyclesDegen (j : ℤ) (i : Fin (n + 1)) :
    simplicialCycles X j n →+ simplicialCycles X j (n + 1) :=
  ((AlgebraicCycle.pullback (cubeForget X i)).comp (simplicialCycles X j n).subtype).codRestrict _
    fun α ↦ pullback_cubeForget_mem_simplicialCycles i α.property

/-- Forgetting admissibility, a degeneracy is the flat pullback of cycles. -/
@[simp]
lemma coe_simplicialCyclesDegen (i : Fin (n + 1)) (α : simplicialCycles X j n) :
    (simplicialCyclesDegen j i α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (cubeForget X i) α.val :=
  (rfl)

/-- The simplicial identity `σ_i σ_l = σ_{l+1} σ_i` for `i ≤ l`. -/
theorem simplicialCyclesDegen_simplicialCyclesDegen {i l : Fin (n + 1)} (h : i ≤ l)
    (α : simplicialCycles X j n) :
    simplicialCyclesDegen j i.castSucc (simplicialCyclesDegen j l α) =
      simplicialCyclesDegen j l.succ (simplicialCyclesDegen j i α) := by
  apply Subtype.ext
  simp only [coe_simplicialCyclesDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp,
    cubeForget_castSucc_cubeForget_of_le h]

/-- If the base has dimension at most `d`, every cycle on a simplex of positive dimension in the
dimension grading `d` is degenerate, in every direction. -/
theorem simplicialCyclesDegen_surjective_of_dim_le {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    (i : Fin (n + 1)) : Function.Surjective (simplicialCyclesDegen (X := X) d i) := by
  have h (m : ℕ) : simplicialCycles X d m = cubicalCycles X d m := by
    rw [simplicialCycles_eq_cyclesOfDimension_of_dim_le hX,
      cubicalCycles_eq_cyclesOfDimension_of_dim_le hX]
  have := LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X)
  intro α
  obtain ⟨β, hβ⟩ := cubicalCyclesDegen_surjective_of_dim_le hX i
    ⟨α.val, (h (n + 1)).le α.property⟩
  refine ⟨⟨β.val, (h n).ge β.property⟩, Subtype.ext ?_⟩
  rw [coe_simplicialCyclesDegen, ← coe_cubicalCyclesDegen, hβ]

/-! ### Faces -/

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

include k in
private lemma principalRestriction_mem_simplicialCycles (i : Fin (n + 2))
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin (n + 1)); X) ℤ} (hα : α ∈ simplicialCycles X j (n + 1)) :
    principalRestriction (simplexMap X i.succAbove) (simplexCoord X (n + 1) i) α ∈
      simplicialCycles X j n := by
  have hi : ⇑i.succAboveOrderEmb.toOrderHom = i.succAbove := Fin.coe_succAboveOrderEmb i
  refine mem_simplicialCycles_iff.mpr fun y hy ↦ mem_admissibleSimplexPoints_iff.mpr <|
    mem_pointsOfDimension_and_closure_of_mem_support_principalRestriction k
      (P := IsAdmissibleSimplexSupport X j (n + 1)) (Q := IsAdmissibleSimplexSupport X j n)
      (fun _ _ hZ h ↦ (hZ.preimage i.succAboveOrderEmb.toOrderHom).mono (by rwa [hi]))
      (fun x hx ↦ ?_) hy
  rw [add_assoc, ← Nat.cast_add_one]
  exact mem_admissibleSimplexPoints_iff.mp (mem_simplicialCycles_iff.mp hα hx)

/-- The face `∂_i` on simplicial cycles: the pullback of a cycle to the face `t_i = 0` of the
simplex, with intersection multiplicities. -/
def simplicialFace (j : ℤ) (i : Fin (n + 2)) :
    simplicialCycles X j (n + 1) →+ simplicialCycles X j n :=
  ((principalRestriction (simplexMap X i.succAbove) (simplexCoord X (n + 1) i)).comp
    (simplicialCycles X j (n + 1)).subtype).codRestrict _
      fun α ↦ principalRestriction_mem_simplicialCycles k i α.property

/-- Forgetting admissibility, a face is the restriction of cycles to the face of the simplex. -/
@[simp]
lemma coe_simplicialFace (i : Fin (n + 2)) (α : simplicialCycles X j (n + 1)) :
    (simplicialFace k j i α : AlgebraicCycle _ ℤ) =
      principalRestriction (simplexMap X i.succAbove) (simplexCoord X (n + 1) i) α.val :=
  (rfl)

/-- **The first face is the fibre at `1`**: forgetting admissibility, `∂_0` is the restriction of
cycles to the face `x_1 = 1` of the cube. -/
theorem coe_simplicialFace_zero (α : simplicialCycles X j (n + 1)) :
    (simplicialFace k j 0 α : AlgebraicCycle _ ℤ) =
      principalRestriction (cubeFace X 0 1) (cubeFaceEquation X 0 1) α.val := by
  have h : cubeFaceEquation X (0 : Fin (n + 1)) 1 = -1 * simplexCoord X (n + 1) 0 := by
    rw [cubeFaceEquation_def, simplexCoord_zero, map_one]
    ring
  ext y
  rw [coe_simplicialFace, principalRestriction_apply, principalRestriction_apply, h,
    principalIntersection_mul_of_isUnit_left isUnit_one.neg, simplexMap_succAbove_zero]

/-- **The last face is the fibre at `0`**: forgetting admissibility, `∂_{n+1}` is the restriction of
cycles to the face `x_{n+1} = 0` of the cube. -/
theorem coe_simplicialFace_last (α : simplicialCycles X j (n + 1)) :
    (simplicialFace k j (Fin.last (n + 1)) α : AlgebraicCycle _ ℤ) =
      principalRestriction (cubeFace X (Fin.last n) 0) (cubeFaceEquation X (Fin.last n) 0)
        α.val := by
  ext y
  rw [coe_simplicialFace, principalRestriction_apply, principalRestriction_apply,
    cubeFaceEquation_def, map_zero, sub_zero, simplexCoord_last, simplexMap_succAbove_last]

/-- **Faces as intersections.** The pushforward of `∂_i α` along the inclusion of the face is the
intersection `t_i · α`. -/
theorem map_simplicialFace (i : Fin (n + 2)) (α : simplicialCycles X j (n + 1)) :
    AlgebraicCycle.map (simplexMap X i.succAbove) height height
        (simplicialFace k j i α : AlgebraicCycle _ ℤ) =
      principalIntersection (simplexCoord X (n + 1) i) (α : AlgebraicCycle _ ℤ) := by
  rw [coe_simplicialFace, map_principalRestriction (ker_simplexMap_succAbove i)]

/-- The coefficients of the faces of an integral closed subscheme `W` of the simplex are the orders
of vanishing of `t_i` on `W`. -/
theorem simplicialFace_single_apply [DecidableEq 𝔸(ULift.{u} (Fin (n + 1)); X)] (i : Fin (n + 2))
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    (f : W ⟶ 𝔸(ULift.{u} (Fin (n + 1)); X)) [IsClosedImmersion f]
    (hf : Function.locallyFinsuppWithin.single (f (genericPoint W)) 1 ∈
      simplicialCycles X j (n + 1))
    {w : W} {y : 𝔸(ULift.{u} (Fin n); X)} (hwy : f w = simplexMap X i.succAbove y) :
    (simplicialFace k j i ⟨_, hf⟩ : AlgebraicCycle _ ℤ) y =
      W.ord (W.germToFunctionField ⊤ (f.appTop (simplexCoord X (n + 1) i))) w := by
  rw [coe_simplicialFace, principalRestriction_single_apply _ _ f hwy]

/-- The face `∂_i` of a cycle whose components are disjoint from the face `t_i = 0` is zero. -/
theorem simplicialFace_eq_zero (i : Fin (n + 2)) {α : simplicialCycles X j (n + 1)}
    (h : ∀ v ∈ (α : AlgebraicCycle _ ℤ).support,
      Disjoint (closure {v}) (Set.range (simplexMap X i.succAbove))) :
    simplicialFace k j i α = 0 :=
  Subtype.ext ((coe_simplicialFace k i α).trans (principalRestriction_eq_zero _ _ h))

/-- The simplicial identity `∂_i ∂_{l+1} = ∂_l ∂_i` for `i ≤ l`. -/
theorem simplicialFace_simplicialFace {i l : Fin (n + 2)} (h : i ≤ l)
    (α : simplicialCycles X j (n + 2)) :
    simplicialFace k j i (simplicialFace k j l.succ α) =
      simplicialFace k j l (simplicialFace k j i.castSucc α) := by
  have hi : l.succ.succAbove i = i.castSucc := Fin.succAbove_succ_of_le _ _ h
  have hl : i.castSucc.succAbove l = l.succ := Fin.succAbove_castSucc_of_le _ _ h
  have ei : (simplexMap X l.succ.succAbove).appTop (simplexCoord X (n + 2) i.castSucc) =
      simplexCoord X (n + 1) i := simplexMap_appTop_simplexCoord_of_iff (by simp [← hi])
  have el : (simplexMap X i.castSucc.succAbove).appTop (simplexCoord X (n + 2) l.succ) =
      simplexCoord X (n + 1) l := simplexMap_appTop_simplexCoord_of_iff (by simp [← hl])
  apply Subtype.ext
  rw [coe_simplicialFace, coe_simplicialFace, coe_simplicialFace, coe_simplicialFace, ← ei, ← el]
  refine principalRestriction_principalRestriction_comm_of_isPullback k (d := j + n)
    (ker_simplexMap_succAbove _) (ker_simplexMap_succAbove _)
    (isPullback_simplexMap_succAbove_succAbove h) (by push_cast; omega)
    (simplicialCycles_le_cyclesOfDimension α.property) fun v hv z hvz ↦ ?_
  -- The double face of the closure of `v` has dimension at most `j + n`.
  refine isAdmissibleSimplexSupport_iff.mp
    (mem_admissibleSimplexPoints_iff.mp (mem_simplicialCycles_iff.mp α.property hv)).2
      (i.succAboveOrderEmb.trans l.succ.succAboveOrderEmb) z ?_
  rw [RelEmbedding.coe_trans, Fin.coe_succAboveOrderEmb, Fin.coe_succAboveOrderEmb,
    ← simplexMap_comp, Set.mem_preimage, Scheme.Hom.comp_apply]
  exact specializes_iff_mem_closure.mp hvz

/-! ### Faces of degenerate cycles -/

private lemma simplicialFace_simplicialCyclesDegen_of_section {i : Fin (n + 1)} {l : Fin (n + 2)}
    (hl : simplexMap X l.succAbove ≫ cubeForget X i = 𝟙 _) (α : simplicialCycles X j n) :
    simplicialFace k j l (simplicialCyclesDegen j i α) = α := by
  apply Subtype.ext
  rw [coe_simplicialFace, coe_simplicialCyclesDegen]
  exact principalRestriction_pullback_of_section hl (ker_simplexMap_succAbove l)
    (not_isFiberGenericPoint_of_comp_cubeForget_eq_id hl) _

/-- The simplicial identity `∂_i σ_i = id`. -/
@[simp]
theorem simplicialFace_castSucc_simplicialCyclesDegen (i : Fin (n + 1))
    (α : simplicialCycles X j n) :
    simplicialFace k j i.castSucc (simplicialCyclesDegen j i α) = α :=
  simplicialFace_simplicialCyclesDegen_of_section k (simplexMap_succAbove_castSucc_cubeForget i) α

/-- The simplicial identity `∂_{i+1} σ_i = id`. -/
@[simp]
theorem simplicialFace_succ_simplicialCyclesDegen (i : Fin (n + 1)) (α : simplicialCycles X j n) :
    simplicialFace k j i.succ (simplicialCyclesDegen j i α) = α :=
  simplicialFace_simplicialCyclesDegen_of_section k (simplexMap_succAbove_succ_cubeForget i) α

/-- A face commutes with a degeneracy if its vertex has a single preimage `i'` under the map of
vertices underlying the degeneracy. -/
private lemma simplicialFace_simplicialCyclesDegen_of_iff {l : Fin (n + 2)} {i : Fin (n + 2)}
    {i' : Fin (n + 3)} {l' : Fin (n + 1)} (h : ∀ x, l.predAbove x = i ↔ x = i')
    (w : l.predAbove ∘ i'.succAbove = i.succAbove ∘ l'.predAbove)
    (α : simplicialCycles X j (n + 1)) :
    simplicialFace k j i' (simplicialCyclesDegen j l α) =
      simplicialCyclesDegen j l' (simplicialFace k j i α) := by
  have H := isPullback_simplexMap_succAbove (S := X) h w
  have e := simplexMap_appTop_simplexCoord_of_iff (S := X) h
  simp only [simplexMap_predAbove] at H e
  apply Subtype.ext
  rw [coe_simplicialFace, coe_simplicialCyclesDegen, coe_simplicialCyclesDegen, coe_simplicialFace,
    ← e]
  exact principalRestriction_pullback_of_isPullback k 1 H _ _

/-- The simplicial identity `∂_i σ_{l+1} = σ_l ∂_i` for `i ≤ l`. -/
theorem simplicialFace_castSucc_simplicialCyclesDegen_succ {i : Fin (n + 2)} {l : Fin (n + 1)}
    (h : i ≤ l.castSucc) (α : simplicialCycles X j (n + 1)) :
    simplicialFace k j i.castSucc (simplicialCyclesDegen j l.succ α) =
      simplicialCyclesDegen j l (simplicialFace k j i α) :=
  simplicialFace_simplicialCyclesDegen_of_iff k
    (fun _ ↦ Fin.predAbove_eq_iff_of_lt (Fin.le_castSucc_iff.mp h))
    -- The underlying maps of the cofaces and codegeneracies are `succAbove` and `predAbove`.
    congr(⇑($(SimplexCategory.δ_comp_σ_of_le h)).toOrderHom) α

/-- The simplicial identity `∂_{i+1} σ_l = σ_l ∂_i` for `l < i`. -/
theorem simplicialFace_succ_simplicialCyclesDegen_castSucc {i : Fin (n + 2)} {l : Fin (n + 1)}
    (h : l.castSucc < i) (α : simplicialCycles X j (n + 1)) :
    simplicialFace k j i.succ (simplicialCyclesDegen j l.castSucc α) =
      simplicialCyclesDegen j l (simplicialFace k j i α) :=
  simplicialFace_simplicialCyclesDegen_of_iff k (fun _ ↦ Fin.predAbove_eq_iff_of_gt h)
    -- The underlying maps of the cofaces and codegeneracies are `succAbove` and `predAbove`.
    congr(⇑($(SimplexCategory.δ_comp_σ_of_gt h)).toOrderHom) α

/-! ### The complex -/

omit [IsLocallyNoetherian X]

/-- The faces and degeneracies of face-admissible cycles on the algebraic simplices over `X`, with
the simplicial identities. -/
@[expose] def simplicialCycleFaceDegeneracyData (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) :
    SimplicialObject.FaceDegeneracyData (ModuleCat.{u} ℤ) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  -- Composites and identities in `ModuleCat` evaluate, by definition, to those of the additive
  -- maps, so each identity below is the corresponding statement about simplicial cycles.
  { obj n := ModuleCat.of ℤ (simplicialCycles X j n)
    δ i := ModuleCat.ofHom (simplicialFace k j i).toIntLinearMap
    σ i := ModuleCat.ofHom (simplicialCyclesDegen j i).toIntLinearMap
    δ_comp_δ h := by ext1; exact LinearMap.ext (simplicialFace_simplicialFace k h)
    δ_comp_σ_of_le h := by
      ext1; exact LinearMap.ext (simplicialFace_castSucc_simplicialCyclesDegen_succ k h)
    δ_comp_σ_self i := by
      ext1; exact LinearMap.ext (simplicialFace_castSucc_simplicialCyclesDegen k i)
    δ_comp_σ_succ i := by ext1; exact LinearMap.ext (simplicialFace_succ_simplicialCyclesDegen k i)
    δ_comp_σ_of_gt h := by
      ext1; exact LinearMap.ext (simplicialFace_succ_simplicialCyclesDegen_castSucc k h)
    σ_comp_σ h := by ext1; exact LinearMap.ext (simplicialCyclesDegen_simplicialCyclesDegen h) }

/-- The **simplicial abelian group of face-admissible cycles** of a scheme `X` locally of finite
type over a field, in dimension grading `j`: its `n`-simplices are the cycles of dimension `j + n`
on the algebraic `n`-simplex over `X` which meet all faces in the expected dimension. -/
@[expose] def simplicialCycleModule (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : SimplicialObject (ModuleCat.{u} ℤ) :=
  (simplicialCycleFaceDegeneracyData k X j).toSimplicialObject

/- The `n`-simplices of `simplicialCycleModule` and the terms of `simplicialCycleComplex` are the
groups `simplicialCycles X j n` by definition (`simplicialCycleModule_obj`). The statements below
use this on purpose: they apply the maps of the simplicial object and of the complex to simplicial
cycles. -/

/-- The `n`-simplices are the face-admissible cycles on the `n`-simplex over `X`. -/
@[simp]
lemma simplicialCycleModule_obj (n : ℕ) :
    (simplicialCycleModule k X j) _⦋n⦌ = ModuleCat.of ℤ (simplicialCycles X j n) :=
  (rfl)

/-- The faces are the faces of simplicial cycles. -/
@[simp]
lemma simplicialCycleModule_δ_apply [IsLocallyNoetherian X] (i : Fin (n + 2))
    (α : simplicialCycles X j (n + 1)) :
    (simplicialCycleModule k X j).δ i α = simplicialFace k j i α :=
  congr((ModuleCat.Hom.hom
    $((simplicialCycleFaceDegeneracyData k X j).toSimplicialObject_δ i)) α)

/-- The degeneracies are the degeneracies of simplicial cycles. -/
@[simp]
lemma simplicialCycleModule_σ_apply [IsLocallyNoetherian X] (i : Fin (n + 1))
    (α : simplicialCycles X j n) :
    (simplicialCycleModule k X j).σ i α = simplicialCyclesDegen j i α :=
  congr((ModuleCat.Hom.hom
    $((simplicialCycleFaceDegeneracyData k X j).toSimplicialObject_σ i)) α)

/-- **Bloch's cycle complex** `z_j(X, *)` of a scheme `X` locally of finite type over a field, in
dimension grading `j`: the alternating face map complex of the simplicial abelian group of
face-admissible cycles. Its homology groups are the higher Chow groups of `X`. -/
abbrev simplicialCycleComplex (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (simplicialCycleModule k X j)

/-- The differential of Bloch's cycle complex is the alternating sum of the faces. -/
lemma simplicialCycleComplex_d_apply [IsLocallyNoetherian X] (α : simplicialCycles X j (n + 1)) :
    (simplicialCycleComplex k X j).d (n + 1) n α =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplicialFace k j i α : simplicialCycles X j n) :=
  (SimplicialObject.alternatingFaceMapComplex_d_apply (simplicialCycleModule k X j) α).trans <|
    Finset.sum_congr rfl fun i _ ↦ congrArg (fun β : simplicialCycles X j n ↦
      (-1 : ℤ) ^ (i : ℕ) • β) (simplicialCycleModule_δ_apply k i α)

/-- In degree one the differential is `∂_0 - ∂_1`. In the coordinate `t_1` on the `1`-simplex this
is the fibre at `1` minus the fibre at `0`, by `Chow.coe_simplicialFace_zero` and
`Chow.coe_simplicialFace_last`. -/
lemma simplicialCycleComplex_d_one_apply [IsLocallyNoetherian X] (α : simplicialCycles X j 1) :
    (simplicialCycleComplex k X j).d 1 0 α =
      (simplicialFace k j 0 α - simplicialFace k j 1 α : simplicialCycles X j 0) :=
  (simplicialCycleComplex_d_apply k α).trans
    (by simp [Fin.sum_univ_two, sub_eq_add_neg] : (_ : simplicialCycles X j 0) = _)

/-- The differential of Bloch's cycle complex out of degree `n` vanishes if `j + n ≤ 0`, since its
target consists of cycles of negative dimension. -/
lemma simplicialCycleComplex_d_eq_zero_of_add_nonpos (h : j + n ≤ 0) (m : ℕ) :
    (simplicialCycleComplex k X j).d n m = 0 := by
  by_cases hm : m + 1 = n
  · have : Subsingleton (simplicialCycles X j m) := by
      rw [simplicialCycles_eq_bot_of_neg (by omega)]
      infer_instance
    ext α
    -- the terms of the complex are by definition the groups of simplicial cycles
    exact this.elim _ _
  · exact HomologicalComplex.shape _ _ _ hm

end TauCeti.AlgebraicGeometry.Chow
