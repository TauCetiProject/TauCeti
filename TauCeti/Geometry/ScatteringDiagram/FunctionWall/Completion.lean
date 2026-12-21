/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.Action.Algebra
public import TauCeti.Geometry.ScatteringDiagram.FunctionWall.Exp

/-!
# Function walls on completed coefficient algebras

Compatible weight-zero units in graded quotient algebras act on the coefficient completion by
algebra automorphisms. The action is computed at each finite order, preserves the completion
filtration, and multiplies an element of fixed normal weight by the corresponding integer power of
the completed wall function. If the wall function is one at order zero, every finite action is the
exponential of its logarithmic normal derivation, with nilpotency bound `k + 1` at order `k`.

The quotient gradings need only be preserved by the transition maps; the completion itself need
not have an internal direct-sum grading. The construction uses
`AlgFiltration.completedAlgebraAction` and the finite `GradedAlgebra.functionWallAction`,
including its naturality and exponential comparison.

References: T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i), [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5); M. Gross, P. Hacking,
S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2); M. Carl, M. Pumperla, and B. Siebert,
*A tropical view on Landau–Ginzburg models*,
[arXiv:2205.07753v2](https://arxiv.org/abs/2205.07753v2).

Adapted from `Mei/RingTheory/GradedAlgebra/FunctionWall/Completion.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open TauCeti (completedGroup)

noncomputable section

namespace TauCeti.GradedAlgebra

open CategoryTheory Opposite

section WallFunction

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (F : AlgFiltration A)
  (𝒜 : ∀ k : ℕ, ℤ → Submodule R (A ⧸ F.ideal (k + 1)))
  [∀ k, SetLike.GradedMonoid (𝒜 k)]
  (f : ∀ k, (𝒜 k 0)ˣ)

/-- Compatibility of weight-zero units at adjacent or nonadjacent orders. -/
def WallFunctionCompatible : Prop :=
  ∀ {k l : ℕ} (h : k ≤ l),
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) (f l).val.val = (f k).val.val

theorem wallFunctionCompatible_def :
    WallFunctionCompatible F 𝒜 f ↔ ∀ {k l : ℕ} (h : k ≤ l),
      Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) (f l).val.val =
        (f k).val.val := Iff.rfl

/-- Compatibility in terms of the algebra maps used in the coefficient completion. -/
theorem WallFunctionCompatible.factor_algebraMap (hf : WallFunctionCompatible F 𝒜 f)
    {k l : ℕ} (h : k ≤ l) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1))
        (algebraMap (𝒜 l 0) _ (f l : 𝒜 l 0)) = algebraMap (𝒜 k 0) _ (f k : 𝒜 k 0) :=
  -- The degree-zero algebra map is the inclusion of the underlying submodule.
  (wallFunctionCompatible_def F 𝒜 f).mp hf h

/-- The constant identity family is compatible. -/
theorem WallFunctionCompatible.one : WallFunctionCompatible F 𝒜 (fun _ => 1) := by
  intro k l h
  simp

variable (hf : WallFunctionCompatible F 𝒜 f)

include hf in
private theorem map_wallUnit {k l : ℕ} (h : k ≤ l) :
    Units.map (Ideal.Quotient.factor
        (F.antitone (Nat.add_le_add_right h 1))).toMonoidHom
      (Units.map (algebraMap (𝒜 l 0) _).toMonoidHom (f l)) =
        Units.map (algebraMap (𝒜 k 0) _).toMonoidHom (f k) :=
  -- Units.map acts by the given homomorphism on values.
  Units.ext (hf.factor_algebraMap F 𝒜 f h)

include hf in
/-- The inverses of compatible wall units are compatible under every transition. -/
theorem WallFunctionCompatible.inv : WallFunctionCompatible F 𝒜 (fun k => (f k)⁻¹) := by
  intro k l h
  have he := congrArg (fun u => (u⁻¹).val) (map_wallUnit F 𝒜 f hf h)
  simpa using he

/-- Assemble compatible weight-zero wall functions into a unit of the completion. -/
def completedWallFunction : F.completionˣ where
  val := ⟨fun k => algebraMap (𝒜 k.unop 0) _ (f k.unop : 𝒜 k.unop 0),
    (F.mem_completion_iff _).mpr (hf.factor_algebraMap F 𝒜 f)⟩
  inv := ⟨fun k => algebraMap (𝒜 k.unop 0) _ ((f k.unop)⁻¹ : (𝒜 k.unop 0)ˣ),
    (F.mem_completion_iff _).mpr
      (WallFunctionCompatible.factor_algebraMap F 𝒜 _ (WallFunctionCompatible.inv F 𝒜 f hf))⟩
  val_inv := F.mul_eq_one_of_projection fun k => by
    rw [F.projection_apply, F.projection_apply]
    exact map_mul_eq_one (algebraMap (𝒜 k 0) (A ⧸ F.ideal (k + 1))) (Units.mul_inv (f k))
  inv_val := F.mul_eq_one_of_projection fun k => by
    rw [F.projection_apply, F.projection_apply]
    exact map_mul_eq_one (algebraMap (𝒜 k 0) (A ⧸ F.ideal (k + 1))) (Units.inv_mul (f k))

/-- A completed wall function has the specified weight-zero finite-order value. -/
@[simp]
theorem projection_completedWallFunction (k : ℕ) :
    F.projection k (completedWallFunction F 𝒜 f hf : F.completionˣ) =
      algebraMap (𝒜 k 0) _ (f k : 𝒜 k 0) := by
  simp [completedWallFunction, F.projection_apply]

/-- Projection preserves the inverse of a completed wall unit. -/
@[simp]
theorem projection_completedWallFunction_inv (k : ℕ) :
    F.projection k ((completedWallFunction F 𝒜 f hf)⁻¹ : F.completionˣ) =
      algebraMap (𝒜 k 0) _ ((f k)⁻¹ : (𝒜 k 0)ˣ) := by
  simp [completedWallFunction, F.projection_apply]

/-- Projection computes integer powers of a completed wall unit at the given level. -/
@[simp]
theorem projection_completedWallFunction_zpow (k : ℕ) (i : ℤ) :
    F.projection k (completedWallFunction F 𝒜 f hf ^ i : F.completionˣ) =
      algebraMap (𝒜 k 0) _ (f k ^ i : (𝒜 k 0)ˣ) := by
  have he : Units.map (F.projection k).toMonoidHom (completedWallFunction F 𝒜 f hf) =
      Units.map (algebraMap (𝒜 k 0) _).toMonoidHom (f k) :=
    Units.ext (by
      simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
        projection_completedWallFunction F 𝒜 f hf k)
  have hp := map_zpow (Units.map (F.projection k).toMonoidHom)
    (completedWallFunction F 𝒜 f hf) i
  rw [he, ← map_zpow] at hp
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
    congrArg Units.val hp

/-- The constant wall function one assembles to the identity unit. -/
@[simp]
theorem completedWallFunction_one :
    completedWallFunction F 𝒜 (fun _ => 1) (WallFunctionCompatible.one F 𝒜) = 1 := by
  apply Units.ext
  apply F.completion_ext
  intro k
  rw [projection_completedWallFunction F 𝒜 (fun _ => 1) (WallFunctionCompatible.one F 𝒜)]
  simp

include hf in
/-- Multiplication of compatible families commutes with the transition maps. -/
theorem WallFunctionCompatible.mul (g : ∀ k, (𝒜 k 0)ˣ)
    (hg : WallFunctionCompatible F 𝒜 g) :
    WallFunctionCompatible F 𝒜 (fun k => f k * g k) := by
  intro k l h
  simp [hf h, hg h]

/-- Multiplication of compatible wall functions commutes with completion. -/
@[simp]
theorem completedWallFunction_mul (g : ∀ k, (𝒜 k 0)ˣ)
    (hg : WallFunctionCompatible F 𝒜 g) :
    completedWallFunction F 𝒜 (fun k => f k * g k)
        (WallFunctionCompatible.mul F 𝒜 f hf g hg) =
      completedWallFunction F 𝒜 f hf * completedWallFunction F 𝒜 g hg := by
  apply Units.ext
  apply F.completion_ext
  intro k
  rw [projection_completedWallFunction F 𝒜 (fun k => f k * g k)
    (WallFunctionCompatible.mul F 𝒜 f hf g hg)]
  simp

/-- Inverting compatible wall functions commutes with completion. -/
@[simp]
theorem completedWallFunction_inv :
    completedWallFunction F 𝒜 (fun k => (f k)⁻¹) (WallFunctionCompatible.inv F 𝒜 f hf) =
      (completedWallFunction F 𝒜 f hf)⁻¹ := by
  apply Units.ext
  apply F.completion_ext
  intro k
  rw [projection_completedWallFunction_inv F]
  exact projection_completedWallFunction F 𝒜 _ (WallFunctionCompatible.inv F 𝒜 f hf) k

include hf in
/-- A wall function equal to one at order zero has the standard finite nilpotency bound. -/
theorem wallFunction_sub_one_pow_eq_zero
    (hf₀ : algebraMap (𝒜 0 0) (A ⧸ F.ideal 1) (f 0 : 𝒜 0 0) = 1) (k : ℕ) :
    (algebraMap (𝒜 k 0) (A ⧸ F.ideal (k + 1)) (f k : 𝒜 k 0) - 1) ^ (k + 1) = 0 := by
  have hu : (completedWallFunction F 𝒜 f hf : F.completionˣ).val - 1 ∈
      F.completionIdeal 1 := by
    simpa only [AlgFiltration.completionIdeal_succ, RingHom.mem_ker, map_sub, map_one,
      projection_completedWallFunction F 𝒜 f hf, sub_eq_zero] using hf₀
  simpa only [map_sub, map_one, projection_completedWallFunction F 𝒜 f hf] using
    F.projection_pow_eq_zero hu k

end WallFunction

section Action

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (F : AlgFiltration A)
  (𝒜 : ∀ k : ℕ, ℤ → Submodule R (A ⧸ F.ideal (k + 1)))
  [∀ k, GradedAlgebra (𝒜 k)]
  (h𝒜 : ∀ {k l : ℕ} (h : k ≤ l) {i : ℤ} {a : A ⧸ F.ideal (l + 1)},
    a ∈ 𝒜 l i →
      Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a ∈ 𝒜 k i)
  (f : ∀ k, (𝒜 k 0)ˣ)
  (hf : WallFunctionCompatible F 𝒜 f)

/-- The factor map between two filtered quotients, bundled as a graded ring homomorphism. -/
def gradedQuotientFactor {k l : ℕ} (h : k ≤ l) : 𝒜 l →+*ᵍ 𝒜 k :=
  { Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) with
    map_mem := h𝒜 h }

omit [∀ k, GradedAlgebra (𝒜 k)] in
@[simp] theorem gradedQuotientFactor_apply {k l : ℕ} (h : k ≤ l) (a : A ⧸ F.ideal (l + 1)) :
    gradedQuotientFactor F 𝒜 h𝒜 h a =
      Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a := (rfl)

private def wallGroupMap {k l : ℕ} (h : k ≤ l) : (𝒜 l 0)ˣ →* (𝒜 k 0)ˣ :=
  Units.map (gradedQuotientFactor F 𝒜 h𝒜 h).gradedZeroRingHom.toMonoidHom

private theorem wallGroupMap_val {k l : ℕ} (h : k ≤ l) (u : (𝒜 l 0)ˣ) :
    (wallGroupMap F 𝒜 h𝒜 h u).val.val =
      Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) u.val.val := (rfl)

include h𝒜 in
/-- Wall actions commute with quotient maps whenever the two labels agree after projection. -/
theorem factor_functionWallAction_of_eq {k l : ℕ} (h : k ≤ l)
    (u : (𝒜 l 0)ˣ) (v : (𝒜 k 0)ˣ)
    (huv : Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) u.val.val = v.val.val)
    (a : A ⧸ F.ideal (l + 1)) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) (functionWallAction (𝒜 l) u a) =
      functionWallAction (𝒜 k) v
        (Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a) := by
  have he : wallGroupMap F 𝒜 h𝒜 h u = v :=
    Units.ext (Subtype.ext ((wallGroupMap_val F 𝒜 h𝒜 h u).trans huv))
  subst v
  simpa only [wallGroupMap, gradedQuotientFactor_apply] using
    map_functionWallAction (𝒜 l) (𝒜 k) (gradedQuotientFactor F 𝒜 h𝒜 h) u a

include h𝒜 hf in
/-- Projection intertwines the wall actions of a compatible family at any two orders. -/
theorem factor_functionWallAction {k l : ℕ} (h : k ≤ l) (a : A ⧸ F.ideal (l + 1)) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1))
        (functionWallAction (𝒜 l) (f l) a) =
      functionWallAction (𝒜 k) (f k)
        (Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a) :=
  factor_functionWallAction_of_eq F 𝒜 h𝒜 h _ _ (hf h) a

private def wallGroupDiagram : ℕᵒᵖ ⥤ GrpCat where
  obj k := GrpCat.of ((𝒜 k.unop 0)ˣ)
  map h := GrpCat.ofHom (wallGroupMap F 𝒜 h𝒜 (leOfHom h.unop))
  map_id k := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro u
    apply Units.ext
    apply Subtype.ext
    rw [GrpCat.hom_ofHom, wallGroupMap_val]
    exact DFunLike.congr_fun Ideal.Quotient.factor_eq (u.val : A ⧸ F.ideal (k.unop + 1))
  map_comp h h' := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro u
    apply Units.ext
    apply Subtype.ext
    simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply, wallGroupMap_val]
    exact (Ideal.Quotient.factor_comp_apply
      (F.antitone (Nat.add_le_add_right (leOfHom h.unop) 1))
      (F.antitone (Nat.add_le_add_right (leOfHom h'.unop) 1)) _).symm

private theorem wallGroupDiagram_map_val {k l : ℕ} (h : k ≤ l) (u : (𝒜 l 0)ˣ) :
    ((wallGroupDiagram F 𝒜 h𝒜).map (homOfLE h).op u).val.val =
      Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) u.val.val := by
  simp only [wallGroupDiagram, GrpCat.hom_ofHom]
  exact wallGroupMap_val F 𝒜 h𝒜 h u

private def wallLabel : completedGroup (wallGroupDiagram F 𝒜 h𝒜) :=
  ⟨f, (TauCeti.mem_completedGroup_iff _ _).mpr fun _ _ h =>
    Units.ext (Subtype.ext ((wallGroupDiagram_map_val F 𝒜 h𝒜 h _).trans
      ((wallFunctionCompatible_def F 𝒜 f).mp hf h)))⟩

private theorem wallLabel_one :
    wallLabel F 𝒜 h𝒜 (fun _ => 1) (WallFunctionCompatible.one F 𝒜) = 1 := Subtype.ext rfl

private theorem wallLabel_inv :
    wallLabel F 𝒜 h𝒜 (fun k => (f k)⁻¹) (WallFunctionCompatible.inv F 𝒜 f hf) =
      (wallLabel F 𝒜 h𝒜 f hf)⁻¹ := Subtype.ext rfl

private theorem wallLabel_mul (g : ∀ k, (𝒜 k 0)ˣ)
    (hg : WallFunctionCompatible F 𝒜 g) :
    wallLabel F 𝒜 h𝒜 (fun k => f k * g k) (WallFunctionCompatible.mul F 𝒜 f hf g hg) =
      wallLabel F 𝒜 h𝒜 f hf * wallLabel F 𝒜 h𝒜 g hg := Subtype.ext rfl

private def wallRepresentation (k : ℕ) :
    (wallGroupDiagram F 𝒜 h𝒜).obj (op k) →*
      ((A ⧸ F.ideal (k + 1)) ≃ₐ[R] (A ⧸ F.ideal (k + 1))) :=
  functionWallActionHom (𝒜 k)

@[simp] private theorem wallRepresentation_apply (k : ℕ) (u : (𝒜 k 0)ˣ)
    (a : A ⧸ F.ideal (k + 1)) :
    wallRepresentation F 𝒜 h𝒜 k u a = functionWallAction (𝒜 k) u a := by
  exact congrArg (fun e : _ ≃ₐ[R] _ => e a) (functionWallActionHom_apply (𝒜 k) u)

private theorem wallRepresentation_compatible {k l : ℕ} (h : k ≤ l)
    (u : (wallGroupDiagram F 𝒜 h𝒜).obj (op l)) (a : A ⧸ F.ideal (l + 1)) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1))
        (wallRepresentation F 𝒜 h𝒜 l u a) =
      wallRepresentation F 𝒜 h𝒜 k ((wallGroupDiagram F 𝒜 h𝒜).map (homOfLE h).op u)
        (Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a) := by
  rw [wallRepresentation_apply F 𝒜 h𝒜 l u a,
    wallRepresentation_apply F 𝒜 h𝒜 k ((wallGroupDiagram F 𝒜 h𝒜).map (homOfLE h).op u) _]
  exact factor_functionWallAction_of_eq F 𝒜 h𝒜 h u _
    (wallGroupDiagram_map_val F 𝒜 h𝒜 h u).symm a


/-- The algebra automorphism of the coefficient completion defined by compatible weight-zero
function walls on its quotients. -/
def completedFunctionWallAction : F.completion ≃ₐ[R] F.completion :=
  F.completedAlgebraAction (wallRepresentation F 𝒜 h𝒜) (wallRepresentation_compatible F 𝒜 h𝒜)
    (wallLabel F 𝒜 h𝒜 f hf)

/-- The completed action is evaluated by the finite function-wall action at each order. -/
@[simp]
theorem projection_completedFunctionWallAction (k : ℕ) (x : F.completion) :
    F.projection k (completedFunctionWallAction F 𝒜 h𝒜 f hf x) =
      functionWallAction (𝒜 k) (f k) (F.projection k x) := by
  rw [completedFunctionWallAction,
    F.projection_completedAlgebraAction (wallRepresentation F 𝒜 h𝒜)
      (wallRepresentation_compatible F 𝒜 h𝒜),
    TauCeti.CompletedGroup.projection_apply]
  exact wallRepresentation_apply F 𝒜 h𝒜 k (f k) _

/-- The finite projection formula characterizes the completed automorphism uniquely. -/
theorem completedFunctionWallAction_unique (e : F.completion ≃ₐ[R] F.completion)
    (he : ∀ k x, F.projection k (e x) =
      functionWallAction (𝒜 k) (f k) (F.projection k x)) :
    e = completedFunctionWallAction F 𝒜 h𝒜 f hf := by
  apply AlgEquiv.ext
  intro x
  exact F.completion_ext fun k => (he k x).trans
    (projection_completedFunctionWallAction F 𝒜 h𝒜 f hf k x).symm

/-- The identity wall function acts identically on the completion. -/
@[simp]
theorem completedFunctionWallAction_one :
    completedFunctionWallAction F 𝒜 h𝒜 (fun _ => 1) (WallFunctionCompatible.one F 𝒜) =
      AlgEquiv.refl := by
  rw [completedFunctionWallAction, wallLabel_one, map_one]
  ext x; simp

/-- Inverting every finite wall function inverts the completed action. -/
@[simp]
theorem completedFunctionWallAction_inv :
    completedFunctionWallAction F 𝒜 h𝒜 (fun k => (f k)⁻¹)
        (WallFunctionCompatible.inv F 𝒜 f hf) =
      (completedFunctionWallAction F 𝒜 h𝒜 f hf).symm := by
  rw [completedFunctionWallAction, wallLabel_inv, map_inv]
  exact AlgEquiv.aut_inv _

/-- Projection of the inverse completed action is the inverse finite action. -/
@[simp] theorem projection_completedFunctionWallAction_symm (k : ℕ) (x : F.completion) :
    F.projection k ((completedFunctionWallAction F 𝒜 h𝒜 f hf).symm x) =
      (functionWallAction (𝒜 k) (f k)).symm (F.projection k x) := by
  rw [← completedFunctionWallAction_inv F 𝒜 h𝒜 f hf,
    projection_completedFunctionWallAction F 𝒜 h𝒜 _ (WallFunctionCompatible.inv F 𝒜 f hf),
    functionWallAction_inv]

/-- Multiplying compatible wall functions composes their completed actions. -/
@[simp]
theorem completedFunctionWallAction_mul (g : ∀ k, (𝒜 k 0)ˣ)
    (hg : WallFunctionCompatible F 𝒜 g) :
    completedFunctionWallAction F 𝒜 h𝒜 (fun k => f k * g k)
        (WallFunctionCompatible.mul F 𝒜 f hf g hg) =
      (completedFunctionWallAction F 𝒜 h𝒜 g hg).trans
        (completedFunctionWallAction F 𝒜 h𝒜 f hf) := by
  rw [completedFunctionWallAction, wallLabel_mul F 𝒜 h𝒜 f hf g hg, map_mul]
  ext x; simp [completedFunctionWallAction]

/-- Function walls preserve and reflect every order of the completion filtration. -/
@[simp]
theorem completedFunctionWallAction_mem_completionIdeal_iff (k : ℕ) (x : F.completion) :
    completedFunctionWallAction F 𝒜 h𝒜 f hf x ∈ F.completionIdeal k ↔
      x ∈ F.completionIdeal k :=
  F.completedAlgebraAction_mem_completionIdeal_iff (wallRepresentation F 𝒜 h𝒜)
    (wallRepresentation_compatible F 𝒜 h𝒜) (wallLabel F 𝒜 h𝒜 f hf) x k

/-- On a completed element of fixed normal weight, the wall formula uses an integer power of the
completed wall function, including for negative weights. -/
theorem completedFunctionWallAction_apply_of_mem {i : ℤ} (x : F.completion)
    (hx : ∀ k, F.projection k x ∈ 𝒜 k i) :
    completedFunctionWallAction F 𝒜 h𝒜 f hf x =
      x * (completedWallFunction F 𝒜 f hf ^ i : F.completionˣ) := by
  apply F.completion_ext
  intro k
  rw [projection_completedFunctionWallAction F,
    functionWallAction_apply_of_mem (𝒜 k) (f k) (hx k), map_mul]
  rw [projection_completedWallFunction_zpow F]

/-- The completed function wall is the levelwise exponential of its logarithmic normal derivation.
Equality at every order determines its value on arbitrary completed coefficients, without a finite
homogeneous support assumption. -/
theorem projection_completedFunctionWallAction_eq_exp
    (hf₀ : algebraMap (𝒜 0 0) (A ⧸ F.ideal 1) (f 0 : 𝒜 0 0) = 1)
    (k : ℕ) [Module ℚ (A ⧸ F.ideal (k + 1))] (x : F.completion) :
    F.projection k (completedFunctionWallAction F 𝒜 h𝒜 f hf x) =
      IsNilpotent.exp (functionWallDerivation (𝒜 k) (f k)).toLinearMap
        (F.projection k x) := by
  rw [projection_completedFunctionWallAction F]
  exact LinearMap.congr_fun (functionWallAction_eq_exp (𝒜 k) (f k)
    ⟨k + 1, wallFunction_sub_one_pow_eq_zero F 𝒜 f hf hf₀ k⟩) _

end Action

end TauCeti.GradedAlgebra
