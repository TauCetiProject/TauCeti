/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.RingQuot
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.MonoidAlgebra.FreeGroup

/-!
# The cyclic presentation of the GL double affine Hecke algebra

`TauCeti.DoubleAffineHeckeAlgebra k q t n` has `n + 1` Laurent generators, `n` finite
Hecke generators and a rotation `π`. The Laurent generators have no determinant constraint.
We use the GL version of the double affine relations (cf. I. G. Macdonald, *Affine Hecke
Algebras and Orthogonal Polynomials*, §§3.4–3.5, 4.7). The finite generators satisfy
`(Tᵢ - t)(Tᵢ + 1) = 0`, and rotation takes the last coordinate to `q⁻¹` times the first.

Use `DoubleAffineHeckeAlgebra.lift` to extend a `CyclicData` family of units satisfying the
relations to an algebra map. This construction follows `TauCeti.TypeAHeckeAlgebra.lift`.
To prove two maps equal, use `DoubleAffineHeckeAlgebra.hom_ext` to check just `X`, `T` and `π`;
their inverses need not be checked separately.
-/

public section

noncomputable section

namespace TauCeti

variable (k : Type*) [CommRing k] (q t : kˣ) (n : ℕ)

namespace DoubleAffineHeckeAlgebra

/-- The cyclic GL presentation in a `k`-algebra `A`, with indices starting at zero.
Conjugation relations are written with the rotation moved to the right. When `n = 1`,
`wrap_T` asserts commutation with `π²`, not triviality of the sole Hecke generator.
When `n = 0`, only the quantum torus relation `π X₀ = q⁻¹ X₀ π` remains. -/
@[ext]
structure CyclicData (k A : Type*) [CommRing k] [Semiring A] [Algebra k A] (q t : kˣ) (n : ℕ) where
  /-- Laurent coordinates. -/
  X : Fin (n + 1) → Aˣ
  /-- Finite Hecke generators, in the normalization `T = vU` when `t = v²`. -/
  T : Fin n → Aˣ
  /-- Cyclic rotation. -/
  π : Aˣ
  /-- The coordinates commute. -/
  commute_X : ∀ i j, Commute (X i) (X j)
  /-- The finite quadratic relation. -/
  quadratic : ∀ i, (T i : A) * T i = algebraMap k A ((t : k) - 1) * T i + algebraMap k A t
  /-- Adjacent braid relation. -/
  braid : ∀ i j, i.val + 1 = j.val → T i * T j * T i = T j * T i * T j
  /-- Distant finite generators commute. -/
  distant : ∀ i j, i.val + 1 < j.val → Commute (T i) (T j)
  /-- Bernstein relation on consecutive coordinates. -/
  cross : ∀ i, (T i : A) * X i.castSucc * T i = algebraMap k A t * X i.succ
  /-- The crossing fixes coordinates away from its two strands. -/
  cross_distant : ∀ i j, j ≠ i.castSucc → j ≠ i.succ → Commute (T i) (X j)
  /-- Rotation advances each nonfinal coordinate. -/
  cyclic_X : ∀ i : Fin n, π * X i.castSucc = X i.succ * π
  /-- Passing the last coordinate contributes `q⁻¹`. -/
  wrap_X : (π : A) * X (Fin.last n) = algebraMap k A (↑q⁻¹ : k) * X 0 * π
  /-- Rotation advances each nonfinal finite generator. -/
  cyclic_T : ∀ i j, i.val + 1 = j.val → π * T i = T j * π
  /-- Two rotations carry the last finite generator to the first. -/
  wrap_T : ∀ i j, i.val + 1 = n → j.val = 0 → π ^ 2 * T i = T j * π ^ 2

private inductive Letter (n : ℕ)
  | X (i : Fin (n + 1))
  | T (i : Fin n)
  | rot

private abbrev Words (k : Type*) [CommRing k] (n : ℕ) := MonoidAlgebra k (FreeGroup (Letter n))

private def letter {n : ℕ} (a : Letter n) : Words k n :=
  MonoidAlgebra.of k _ (FreeGroup.of a)

-- Keep the presentation internal: users work with the bundled relations on units.
private inductive Rel : Words k n → Words k n → Prop
  | commute_X (i j : Fin (n + 1)) :
      Rel (letter k (.X i) * letter k (.X j)) (letter k (.X j) * letter k (.X i))
  | quadratic (i : Fin n) :
      Rel (letter k (.T i) * letter k (.T i))
        (algebraMap k _ ((t : k) - 1) * letter k (.T i) + algebraMap k _ t)
  | braid (i j : Fin n) (h : i.val + 1 = j.val) :
      Rel (letter k (.T i) * letter k (.T j) * letter k (.T i))
        (letter k (.T j) * letter k (.T i) * letter k (.T j))
  | distant (i j : Fin n) (h : i.val + 1 < j.val) :
      Rel (letter k (.T i) * letter k (.T j)) (letter k (.T j) * letter k (.T i))
  | cross (i : Fin n) :
      Rel (letter k (.T i) * letter k (.X i.castSucc) * letter k (.T i))
        (algebraMap k _ t * letter k (.X i.succ))
  | cross_distant (i : Fin n) (j : Fin (n + 1)) (h : j ≠ i.castSucc) (h' : j ≠ i.succ) :
      Rel (letter k (.T i) * letter k (.X j)) (letter k (.X j) * letter k (.T i))
  | cyclic_X (i : Fin n) :
      Rel (letter k .rot * letter k (.X i.castSucc)) (letter k (.X i.succ) * letter k .rot)
  | wrap_X :
      Rel (letter k .rot * letter k (.X (Fin.last n)))
        (algebraMap k _ (↑q⁻¹ : k) * letter k (.X 0) * letter k .rot)
  | cyclic_T (i j : Fin n) (h : i.val + 1 = j.val) :
      Rel (letter k .rot * letter k (.T i)) (letter k (.T j) * letter k .rot)
  | wrap_T (i j : Fin n) (h : i.val + 1 = n) (h' : j.val = 0) :
      Rel (letter k .rot ^ 2 * letter k (.T i)) (letter k (.T j) * letter k .rot ^ 2)

end DoubleAffineHeckeAlgebra

/-- The double affine Hecke algebra of `GL (n + 1)` with rotation parameter `q` and
finite Hecke parameter `t`, given by the cyclic presentation. -/
def DoubleAffineHeckeAlgebra : Type _ := RingQuot (DoubleAffineHeckeAlgebra.Rel k q t n)

@[no_expose] instance : Ring (DoubleAffineHeckeAlgebra k q t n) :=
  inferInstanceAs (Ring (RingQuot (DoubleAffineHeckeAlgebra.Rel k q t n)))

@[no_expose] instance : Algebra k (DoubleAffineHeckeAlgebra k q t n) :=
  inferInstanceAs (Algebra k (RingQuot (DoubleAffineHeckeAlgebra.Rel k q t n)))

namespace DoubleAffineHeckeAlgebra

variable {k q t n} {A : Type*} [Semiring A] [Algebra k A]

/-- The quadratic relation expresses the inverse Hecke generator in terms of `T` and scalars.
Use this rewrite explicitly so that `simp` can still cancel inverse pairs. -/
theorem CyclicData.val_inv_T {B : Type*} [Ring B] [Algebra k B]
    (d : CyclicData k B q t n) (i : Fin n) :
    ↑(d.T i)⁻¹ = algebraMap k B (↑t⁻¹ : k) * (↑(d.T i) - algebraMap k B ((t : k) - 1)) := by
  apply Units.inv_eq_of_mul_eq_one_left
  rw [mul_assoc, sub_mul, d.quadratic, add_sub_cancel_left, ← map_mul, t.inv_mul, map_one]

/-- A finite crossing commutes with the product of the two coordinates it crosses. -/
theorem CyclicData.commute_T_X_mul_X (d : CyclicData k A q t n) (i : Fin n) :
    Commute (d.T i) (d.X i.castSucc * d.X i.succ) := by
  let s := Units.map (algebraMap k A).toMonoidHom t
  have hs (x : Aˣ) : Commute s x := Units.ext (Algebra.commutes (t : k) (x : A))
  have h : d.T i * d.X i.castSucc * d.T i = s * d.X i.succ := Units.ext (d.cross i)
  apply mul_left_cancel (a := s)
  calc
    _ = d.T i * d.X i.castSucc * (s * d.X i.succ) := by
      simp only [mul_assoc, (hs _).left_comm]
    _ = s * d.X i.succ * (d.X i.castSucc * d.T i) := by
      rw [← h]; simp only [mul_assoc]
    _ = _ := by rw [mul_assoc, (d.commute_X _ _).left_comm, mul_assoc]

private def image (F : Words k n →ₐ[k] A) (a : Letter n) : Aˣ :=
  ((F : Words k n →* A).comp (MonoidAlgebra.of k _)).toHomUnits (FreeGroup.of a)

private theorem val_image (F : Words k n →ₐ[k] A) (a : Letter n) :
    (image F a : A) = F (letter k a) := by
  simp only [image, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, AlgHom.coe_toMonoidHom,
    letter]

private def ofRel (F : Words k n →ₐ[k] A) (h : ∀ ⦃x y⦄, Rel k q t n x y → F x = F y) :
    CyclicData k A q t n where
  X i := image F (.X i)
  T i := image F (.T i)
  π := image F .rot
  commute_X i j := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.commute_X i j)
  quadratic i := by
    simpa only [val_image, map_mul, map_add, AlgHom.commutes] using h (.quadratic i)
  braid i j hij := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.braid i j hij)
  distant i j hij := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.distant i j hij)
  cross i := by
    simpa only [val_image, map_mul, AlgHom.commutes] using h (.cross i)
  cross_distant i j hi hj := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.cross_distant i j hi hj)
  cyclic_X i := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.cyclic_X i)
  wrap_X := by
    simpa only [val_image, map_mul, AlgHom.commutes] using h .wrap_X
  cyclic_T i j hij := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.cyclic_T i j hij)
  wrap_T i j hi hj := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, val_image, map_mul, map_pow] using
      h (.wrap_T i j hi hj)

variable (q t n) in
/-- The canonical units of the cyclic presentation, with their defining relations. -/
def generators : CyclicData k (DoubleAffineHeckeAlgebra k q t n) q t n :=
  ofRel (RingQuot.mkAlgHom k (Rel k q t n)) (fun _ _ h ↦ RingQuot.mkAlgHom_rel k h)

variable (d : CyclicData k A q t n)

private def assign : Letter n → Aˣ
  | .X i => d.X i
  | .T i => d.T i
  | .rot => d.π

private theorem assign_ofRel (F : Words k n →ₐ[k] A)
    (h : ∀ ⦃x y⦄, Rel k q t n x y → F x = F y) (a : Letter n) :
    assign (ofRel F h) a = image F a := by
  cases a <;> rfl

private theorem val_generator (a : Letter n) :
    (assign (generators q t n) a : DoubleAffineHeckeAlgebra k q t n) =
      RingQuot.mkAlgHom k (Rel k q t n) (letter k a) := by
  exact (congrArg Units.val (assign_ofRel (RingQuot.mkAlgHom k (Rel k q t n))
    (fun _ _ h ↦ RingQuot.mkAlgHom_rel k h) a)).trans (val_image _ a)

/-- Algebra maps out of the double affine Hecke algebra are determined by the images of
the Laurent coordinates, the finite Hecke generators and the rotation. -/
@[ext high]
theorem hom_ext {F G : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A}
    (hX : ∀ i, F ((generators q t n).X i) = G ((generators q t n).X i))
    (hT : ∀ i, F ((generators q t n).T i) = G ((generators q t n).T i))
    (hπ : F (generators q t n).π = G (generators q t n).π) : F = G := by
  apply RingQuot.ringQuot_ext' k F G
  apply MonoidAlgebra.algHom_ext_freeGroup
  intro a
  -- `erw` sees through `letter` and the algebra's definition as a `RingQuot`.
  erw [AlgHom.comp_apply, AlgHom.comp_apply, ← val_generator]
  cases a with
  | X i => exact hX i
  | T i => exact hT i
  | rot => exact hπ

/-- The values of the Laurent coordinates, Hecke generators, rotation and their inverses. -/
def CyclicData.generatorSet : Set A :=
  {x | ∃ u ∈ Set.range d.X ∪ Set.range d.T ∪ {d.π}, x = ↑u ∨ x = ↑u⁻¹}

/-- Membership records a generator and a choice of its value or its inverse value. -/
@[simp]
theorem CyclicData.mem_generatorSet_iff {x : A} : x ∈ d.generatorSet ↔
    ∃ u ∈ Set.range d.X ∪ Set.range d.T ∪ {d.π}, x = ↑u ∨ x = ↑u⁻¹ := (Iff.rfl)

/-- The canonical units and their inverses generate the double affine Hecke algebra.
Use `Algebra.adjoin_induction` with this equality to reason about arbitrary elements. -/
theorem adjoin_generatorSet : Algebra.adjoin k (generators q t n).generatorSet = ⊤ := by
  let p : Words k n →ₐ[k] DoubleAffineHeckeAlgebra k q t n := RingQuot.mkAlgHom k (Rel k q t n)
  let f := ((p : Words k n →* DoubleAffineHeckeAlgebra k q t n).comp
    (MonoidAlgebra.of k _)).toHomUnits
  have hf (a : Letter n) : f (FreeGroup.of a) ∈ Set.range (generators q t n).X ∪
      Set.range (generators q t n).T ∪ {(generators q t n).π} := by
    have ha : f (FreeGroup.of a) = assign (generators q t n) a := by
      apply Units.ext
      exact (val_image p a).trans (val_generator a).symm
    rw [ha]
    cases a with
    | X i => exact Or.inl (Or.inl ⟨i, rfl⟩)
    | T i => exact Or.inl (Or.inr ⟨i, rfl⟩)
    | rot => exact Or.inr rfl
  have hp : Function.Surjective p := RingQuot.mkAlgHom_surjective k (Rel k q t n)
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  obtain ⟨w, rfl⟩ := hp x
  induction w using MonoidAlgebra.induction_on with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  | of g =>
    have hval (w) : ↑(f w) = p (MonoidAlgebra.of k _ w) := by
      simp only [f, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, AlgHom.coe_toMonoidHom]
    rw [← hval]
    induction g with
    | one => rw [map_one, Units.val_one]; exact one_mem _
    | of a =>
      apply Algebra.subset_adjoin
      exact (CyclicData.mem_generatorSet_iff _).mpr ⟨_, hf a, Or.inl rfl⟩
    | inv_of a _ =>
      rw [map_inv]
      apply Algebra.subset_adjoin
      exact (CyclicData.mem_generatorSet_iff _).mpr ⟨_, hf a, Or.inr rfl⟩
    | mul x y hx hy => rw [map_mul, Units.val_mul]; exact mul_mem hx hy

private def eval : Words k n →ₐ[k] A :=
  MonoidAlgebra.lift k A _ ((Units.coeHom A).comp (FreeGroup.lift (assign d)))

private theorem eval_letter (a : Letter n) : eval d (letter k a) = assign d a := by
  simp only [eval, letter, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    FreeGroup.lift_apply_of, Units.coeHom_apply]

private theorem eval_rel ⦃x y : Words k n⦄ (h : Rel k q t n x y) : eval d x = eval d y := by
  cases h <;> simp only [map_mul, map_add, map_pow, AlgHom.commutes, eval_letter, assign]
  case commute_X i j => simpa only [Units.val_mul] using congrArg Units.val (d.commute_X i j).eq
  case quadratic i => exact d.quadratic i
  case braid i j h => simpa only [Units.val_mul] using congrArg Units.val (d.braid i j h)
  case distant i j h => simpa only [Units.val_mul] using congrArg Units.val (d.distant i j h).eq
  case cross i => exact d.cross i
  case cross_distant i j h h' =>
    simpa only [Units.val_mul] using congrArg Units.val (d.cross_distant i j h h').eq
  case cyclic_X i => simpa only [Units.val_mul] using congrArg Units.val (d.cyclic_X i)
  case wrap_X => exact d.wrap_X
  case cyclic_T i j h => simpa only [Units.val_mul] using congrArg Units.val (d.cyclic_T i j h)
  case wrap_T i j h h' =>
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
      congrArg Units.val (d.wrap_T i j h h')

private def evalEquiv : CyclicData k A q t n ≃
    { F : Words k n →ₐ[k] A // ∀ ⦃x y⦄, Rel k q t n x y → F x = F y } where
  toFun d := ⟨eval d, eval_rel d⟩
  invFun F := ofRel F.val F.property
  left_inv d := by
    have h (a : Letter n) : assign (ofRel (eval d) (eval_rel d)) a = assign d a := by
      apply Units.ext
      rw [assign_ofRel, val_image, eval_letter]
    exact CyclicData.ext (funext fun i ↦ h (.X i)) (funext fun i ↦ h (.T i)) (h .rot)
  right_inv F := by
    apply Subtype.ext
    apply MonoidAlgebra.algHom_ext_freeGroup
    intro a
    -- The extensionality lemma gives the raw monomial; `eval_letter` matches `letter`.
    change eval (ofRel F.val F.property) (letter k a) = F.val (letter k a)
    rw [eval_letter, assign_ofRel, val_image]

/-- The universal property of the cyclic presentation: a choice of units satisfying the
relations extends uniquely to an algebra map. The inverse reads off the generator images. -/
def lift : CyclicData k A q t n ≃ (DoubleAffineHeckeAlgebra k q t n →ₐ[k] A) :=
  evalEquiv.trans (RingQuot.liftAlgHom k)

private theorem lift_letter (a : Letter n) :
    lift d (assign (generators q t n) a) = assign d a := by
  rw [val_generator]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k (eval d) (eval_rel d) _).trans (eval_letter d a)

/-- The extension takes each Laurent coordinate to the specified unit. -/
@[simp]
theorem lift_X (i : Fin (n + 1)) : lift d ((generators q t n).X i) = d.X i :=
  lift_letter d (.X i)

/-- The extension takes each Hecke generator to the specified unit. -/
@[simp]
theorem lift_T (i : Fin n) : lift d ((generators q t n).T i) = d.T i :=
  lift_letter d (.T i)

/-- The extension takes the rotation to the specified unit. -/
@[simp]
theorem lift_π : lift d (generators q t n).π = d.π :=
  lift_letter d .rot

/-- The extension preserves all integral powers of a Laurent coordinate. -/
@[simp]
theorem lift_zpow_X (i : Fin (n + 1)) (m : ℤ) :
    lift d (↑((generators q t n).X i ^ m)) = ↑(d.X i ^ m) :=
  Units.map_val_zpow (lift_X d i) m

/-- The extension preserves all integral powers of a Hecke generator. -/
@[simp]
theorem lift_zpow_T (i : Fin n) (m : ℤ) :
    lift d (↑((generators q t n).T i ^ m)) = ↑(d.T i ^ m) :=
  Units.map_val_zpow (lift_T d i) m

/-- The extension preserves all integral powers of the rotation. -/
@[simp]
theorem lift_zpow_π (m : ℤ) : lift d (↑((generators q t n).π ^ m)) = ↑(d.π ^ m) :=
  Units.map_val_zpow (lift_π d) m

/-- The extension preserves inverse Laurent coordinates. -/
@[simp]
theorem lift_inv_X (i : Fin (n + 1)) :
    lift d (↑((generators q t n).X i)⁻¹) = ↑(d.X i)⁻¹ := by
  simpa only [zpow_neg_one] using lift_zpow_X d i (-1)

/-- The extension preserves inverse Hecke generators. -/
@[simp]
theorem lift_inv_T (i : Fin n) : lift d (↑((generators q t n).T i)⁻¹) = ↑(d.T i)⁻¹ := by
  simpa only [zpow_neg_one] using lift_zpow_T d i (-1)

/-- The extension preserves the inverse rotation. -/
@[simp]
theorem lift_inv_π : lift d (↑(generators q t n).π⁻¹) = ↑d.π⁻¹ := by
  simpa only [zpow_neg_one] using lift_zpow_π d (-1)

/-- Extending the canonical generators gives the identity. -/
@[simp]
theorem lift_generators : lift (generators q t n) = AlgHom.id k _ := by
  apply hom_ext <;> simp

/-- The identity map corresponds to the canonical generators. -/
@[simp]
theorem lift_symm_id : lift.symm (AlgHom.id k (DoubleAffineHeckeAlgebra k q t n)) =
    generators q t n :=
  lift.symm_apply_eq.mpr lift_generators.symm

variable (F : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A)

private theorem lift_symm_assign (a : Letter n) :
    assign (lift.symm F) a = Units.map F.toMonoidHom (assign (generators q t n) a) := by
  apply Units.ext
  rw [Units.coe_map, ← lift_letter, Equiv.apply_symm_apply, RingHom.coe_toMonoidHom,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The Laurent coordinates associated to an algebra map. -/
@[simp]
theorem lift_symm_X (i : Fin (n + 1)) :
    (lift.symm F).X i = Units.map F.toMonoidHom ((generators q t n).X i) :=
  lift_symm_assign F (.X i)

/-- The Hecke generators associated to an algebra map. -/
@[simp]
theorem lift_symm_T (i : Fin n) :
    (lift.symm F).T i = Units.map F.toMonoidHom ((generators q t n).T i) :=
  lift_symm_assign F (.T i)

/-- The rotation associated to an algebra map. -/
@[simp]
theorem lift_symm_π : (lift.symm F).π = Units.map F.toMonoidHom (generators q t n).π :=
  lift_symm_assign F .rot

end DoubleAffineHeckeAlgebra

end TauCeti
