/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Basic

/-!
# Submodules of a product module over a product of rings

Let `R i` be a family of semirings indexed by an arbitrary type `ι` and `M i` an `R i`-module for
each `i`, so that `∀ i, M i` is a module over the product ring `∀ i, R i`. A family of submodules
`p i ≤ M i` gives the product submodule `TauCeti.piRing p`, and a submodule `P` of `∀ i, M i`
has the components `P.component i ≤ M i`, its images under the coordinate projections. Every
submodule lies in the product of its components, and the components of a product are its
factors.

For a finite index type every submodule is the product of its components, as every ideal of
`∀ i, R i` is (`Ideal.piOrderIso`). For an infinite index type this can fail: in
`∀ n : ℕ, ZMod 2` the finitely supported families form an ideal whose components are all `⊤`.
A submodule `P` that contains every family vanishing on a finite set `S` of indices is, however,
the product of its components, and its components are `⊤` outside `S`. This hypothesis holds
when `P` contains `a • ⊤` for an `a` whose coordinates act surjectively outside `S` (for
instance, are units there). The index of a product of submodules is in
`TauCeti.LinearAlgebra.Submodule.Pi.Index`.

Such products arise for a module over a finite product of local rings, such as the product of
the quotients `O_𝔭/mO_𝔭` of the completions of a Dedekind domain `O`, for a nonzero `m` of `O`,
over the finitely many primes `𝔭` dividing `(m)`. Over an infinite product, finite index
alone does not suffice: a maximal ideal of `∀ n : ℕ, ZMod 2` containing the finitely supported
families has index two and is not a product. What applies there is the finite-set hypothesis,
for instance to a submodule of a power of the integral finite adeles of a Dedekind domain that
contains `m • ⊤` for a nonzero `m` of the domain, which is a unit at all but finitely many
places.

Declarations whose first explicit argument is a submodule `P` of `∀ i, M i` are in the namespace
`Submodule` for dot notation. `Set.component_span` takes a set. The others are in `TauCeti`.

## Main definitions

* `TauCeti.piRing`: the product of a family of submodules, over the product ring.
* `Submodule.component`: the image of a submodule under a coordinate projection.

## Main results

* `TauCeti.gc_component_piRing`: components and products form a Galois connection; so both are
  monotone and a submodule lies in the product of its components
  (`Submodule.le_piRing_component`).
* `TauCeti.component_piRing`: the components of a product are its factors; so components and
  products form a Galois insertion (`TauCeti.giComponentPiRing`), and products are injective
  and ordered as their factors (`TauCeti.piRing_injective`, `TauCeti.piRing_le_piRing_iff`).
* `Set.component_span`: projecting a span gives the span of the projected generators.
* `TauCeti.ideal_pi_eq_piRing`: for ideals, the product is `Ideal.pi`.
* `Submodule.piRing_component_eq`: a submodule containing every family vanishing on a finite set
  of indices is the product of its components; `Submodule.piRing_component_eq_of_finite`: over a
  finite index type, every submodule is.
* `Submodule.component_eq_top`: the components of such a submodule are `⊤` outside that set.
* `Submodule.single_mem_iff_mem_component`: a one-point family lies in a submodule exactly when
  its value lies in the corresponding component.
* `Submodule.mem_of_forall_smul_mem_of_surjective_off`: a submodule of `∀ i, M i` containing
  `a • ⊤`, for an `a` whose coordinates act surjectively outside `S`, contains every family
  vanishing on `S`.
-/

public section

open Function Submodule

namespace TauCeti

variable {ι : Type*} {R : ι → Type*} {M : ι → Type*} [∀ i, Semiring (R i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module (R i) (M i)]

/-- The product `∏ i, p i` of a family of submodules `p i ≤ M i`, as a submodule of `∀ i, M i`
over the product ring `∀ i, R i`: Mathlib's `AddSubmonoid.pi` of the `p i`, which is closed
under the coordinatewise scalar action. For `M = R` it is `Ideal.pi`. -/
def piRing (p : ∀ i, Submodule (R i) (M i)) : Submodule (∀ i, R i) (∀ i, M i) where
  toAddSubmonoid := AddSubmonoid.pi Set.univ fun i ↦ (p i).toAddSubmonoid
  smul_mem' a _ hx i hi := (p i).smul_mem (a i) (hx i hi)

/-- The additive submonoid underlying the product of the `p i` is the product of the additive
submonoids underlying the `p i`. -/
@[simp]
theorem toAddSubmonoid_piRing (p : ∀ i, Submodule (R i) (M i)) :
    (piRing p).toAddSubmonoid = AddSubmonoid.pi Set.univ fun i ↦ (p i).toAddSubmonoid :=
  (rfl)

/-- A family lies in the product of the `p i` exactly when each of its coordinates lies in `p i`. -/
@[simp]
theorem mem_piRing {p : ∀ i, Submodule (R i) (M i)} {x : ∀ i, M i} :
    x ∈ piRing p ↔ ∀ i, x i ∈ p i := by
  rw [← mem_toAddSubmonoid, toAddSubmonoid_piRing]
  simp [AddSubmonoid.mem_pi]

/-- The `i`-th component of a submodule `P` of `∀ i, M i` over `∀ i, R i`: its image under the
projection to `M i` (Mathlib's `AddSubmonoid.map` along `Pi.evalAddMonoidHom`), a submodule over
`R i`. -/
def _root_.Submodule.component (P : Submodule (∀ i, R i) (∀ i, M i)) (i : ι) :
    Submodule (R i) (M i) where
  toAddSubmonoid := P.toAddSubmonoid.map (Pi.evalAddMonoidHom M i)
  smul_mem' c := by
    classical
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Pi.single i c • x, P.smul_mem _ hx, by simp⟩

/-- The `i`-th component of `P` consists of the `i`-th coordinates of the elements of `P`. -/
@[simp]
theorem _root_.Submodule.mem_component (P : Submodule (∀ i, R i) (∀ i, M i)) {i : ι} {m : M i} :
    m ∈ P.component i ↔ ∃ x ∈ P, x i = m :=
  Iff.rfl

/-- The additive submonoid underlying the `i`-th component of `P` is the image of the additive
submonoid underlying `P` under the projection to `M i`. -/
@[simp]
theorem _root_.Submodule.toAddSubmonoid_component (P : Submodule (∀ i, R i) (∀ i, M i))
    (i : ι) : (P.component i).toAddSubmonoid = P.toAddSubmonoid.map (Pi.evalAddMonoidHom M i) :=
  (rfl)

/-- For ideals, the product is Mathlib's `Ideal.pi`. -/
theorem ideal_pi_eq_piRing (I : ∀ i, Ideal (R i)) : Ideal.pi I = piRing I := by
  ext x
  exact (Ideal.mem_pi I x).trans mem_piRing.symm

/-- The product of the submodules `⊥` is `⊥`. -/
@[simp]
theorem piRing_bot : piRing (fun i ↦ (⊥ : Submodule (R i) (M i))) = ⊥ :=
  toAddSubmonoid_injective <| (toAddSubmonoid_piRing _).trans AddSubmonoid.pi_bot

/-- Taking components and forming products are a Galois connection:
`P.component ≤ p ↔ P ≤ piRing p`. -/
theorem gc_component_piRing :
    GaloisConnection (fun P : Submodule (∀ i, R i) (∀ i, M i) ↦ P.component)
      (piRing : (∀ i, Submodule (R i) (M i)) → _) := fun P p ↦ by
  simp only [Pi.le_def, ← toAddSubmonoid_le, toAddSubmonoid_component, toAddSubmonoid_piRing,
    AddSubmonoid.le_pi_iff, AddSubmonoid.map_le_iff_le_comap, Set.mem_univ, forall_const]

/-- The product of the submodules `⊤` is `⊤`. -/
@[simp]
theorem piRing_top : piRing (fun i ↦ (⊤ : Submodule (R i) (M i))) = ⊤ :=
  gc_component_piRing.u_top

/-- Forming products of submodules is monotone. -/
theorem piRing_monotone : Monotone (piRing : (∀ i, Submodule (R i) (M i)) → _) :=
  gc_component_piRing.monotone_u

/-- Taking components is monotone. -/
theorem component_monotone :
    Monotone (fun P : Submodule (∀ i, R i) (∀ i, M i) ↦ P.component) :=
  gc_component_piRing.monotone_l

/-- A submodule of `∀ i, M i` lies in the product of its components. -/
theorem _root_.Submodule.le_piRing_component (P : Submodule (∀ i, R i) (∀ i, M i)) :
    P ≤ piRing P.component :=
  gc_component_piRing.le_u_l P

/-- The components of the product of a family of submodules are its members. -/
@[simp]
theorem component_piRing (p : ∀ i, Submodule (R i) (M i)) (i : ι) :
    (piRing p).component i = p i := by
  -- On carriers, this is the image of a nonempty product under a coordinate projection.
  refine SetLike.coe_injective ?_
  rw [← coe_toAddSubmonoid, toAddSubmonoid_component, AddSubmonoid.coe_map,
    toAddSubmonoid_piRing, AddSubmonoid.coe_pi]
  exact Set.eval_image_univ_pi ⟨0, fun i _ ↦ (p i).zero_mem⟩

/-- The components of `⊥` are `⊥`. -/
@[simp]
theorem component_bot (i : ι) : (⊥ : Submodule (∀ i, R i) (∀ i, M i)).component i = ⊥ := by
  rw [← piRing_bot, component_piRing]

/-- The components of `⊤` are `⊤`. -/
@[simp]
theorem component_top (i : ι) : (⊤ : Submodule (∀ i, R i) (∀ i, M i)).component i = ⊤ := by
  rw [← piRing_top, component_piRing]

/-- Projecting a span to one factor gives the span of the projected generators. -/
@[simp]
theorem _root_.Set.component_span (s : Set (∀ i, M i)) (i : ι) :
    (span (∀ i, R i) s).component i = span (R i) (eval i '' s) := by
  let f : (∀ i, M i) →ₛₗ[Pi.evalRingHom R i] M i :=
    { toFun := eval i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  -- Both the component and the semilinear map use the image under evaluation at i.
  exact Submodule.map_span f s

/-- Taking components and forming products are a Galois insertion: a family of submodules is
recovered from the components of its product. -/
def giComponentPiRing :
    GaloisInsertion (fun P : Submodule (∀ i, R i) (∀ i, M i) ↦ P.component)
      (piRing : (∀ i, Submodule (R i) (M i)) → _) :=
  gc_component_piRing.toGaloisInsertion fun p i ↦ (component_piRing p i).ge

/-- A family of submodules is determined by its product. -/
theorem piRing_injective : Injective (piRing : (∀ i, Submodule (R i) (M i)) → _) :=
  giComponentPiRing.u_injective

/-- Products of submodules are ordered as their families of factors. -/
@[simp]
theorem piRing_le_piRing_iff {p q : ∀ i, Submodule (R i) (M i)} :
    piRing p ≤ piRing q ↔ p ≤ q :=
  giComponentPiRing.u_le_u_iff

/-- The one-point family at `i` of `m` lies in `P` exactly when `m` lies in the `i`-th component
of `P`. -/
@[simp]
theorem _root_.Submodule.single_mem_iff_mem_component [DecidableEq ι]
    (P : Submodule (∀ i, R i) (∀ i, M i)) {i : ι} {m : M i} :
    Pi.single i m ∈ P ↔ m ∈ P.component i := by
  refine ⟨fun h ↦ (mem_component _).2 ⟨_, h, Pi.single_eq_same i m⟩, fun hm ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (mem_component _).1 hm
  -- `Pi.single i (1 • x i)` is `Pi.single i 1 • x`, coordinate by coordinate.
  have h := Pi.single_op (fun j (a : R j) ↦ a • x j) (fun j ↦ zero_smul (R j) (x j)) i 1
  rw [one_smul] at h
  rw [h]
  exact P.smul_mem (Pi.single i 1) hx

/-- A submodule `P` of `∀ i, M i` that contains every family vanishing on a finite set `S` of
indices is the product of its components. -/
theorem _root_.Submodule.piRing_component_eq (P : Submodule (∀ i, R i) (∀ i, M i))
    (S : Finset ι) (hS : ∀ x : ∀ i, M i, (∀ i ∈ S, x i = 0) → x ∈ P) :
    piRing P.component = P := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) P.le_piRing_component
  -- `x` is the sum of its one-point families at the indices of `S` and of a family vanishing
  -- on `S`.
  have h_eq : x = ∑ i ∈ S, Pi.single i (x i) + fun j ↦ if j ∈ S then 0 else x j := by
    ext j
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs <;> simp
  rw [h_eq]
  exact P.add_mem (P.sum_mem fun i _ ↦ P.single_mem_iff_mem_component.2 (mem_piRing.1 hx i))
    (hS _ fun i hi ↦ by simp [hi])

/-- Over a finite index type, every submodule of `∀ i, M i` is the product of its components. -/
@[simp]
theorem _root_.Submodule.piRing_component_eq_of_finite [Finite ι]
    (P : Submodule (∀ i, R i) (∀ i, M i)) : piRing P.component = P := by
  have := Fintype.ofFinite ι
  refine P.piRing_component_eq Finset.univ fun x hx ↦ ?_
  obtain rfl : x = 0 := funext fun i ↦ hx i (Finset.mem_univ i)
  exact P.zero_mem

/-- The components of a submodule `P` of `∀ i, M i` that contains every family vanishing on a set
`S` of indices are `⊤` outside `S`. -/
theorem _root_.Submodule.component_eq_top (P : Submodule (∀ i, R i) (∀ i, M i)) {S : Set ι}
    (hS : ∀ x : ∀ i, M i, (∀ i ∈ S, x i = 0) → x ∈ P) {i : ι} (hi : i ∉ S) :
    P.component i = ⊤ := by
  classical
  refine eq_top_iff.2 fun m _ ↦
    (mem_component _).2 ⟨Pi.single i m, hS _ fun j hj ↦ ?_, Pi.single_eq_same i m⟩
  exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi) m

/-- Let `a` be an element of `∀ i, R i` whose coordinates act surjectively on the `M i` outside a
set `S` of indices (for instance, are units there). A submodule `P` of `∀ i, M i` that contains
`a • x` for every `x` contains every family vanishing on `S`. -/
theorem _root_.Submodule.mem_of_forall_smul_mem_of_surjective_off
    (P : Submodule (∀ i, R i) (∀ i, M i)) {a : ∀ i, R i} {S : Set ι}
    (ha : ∀ i ∉ S, Surjective fun m : M i ↦ a i • m)
    (hP : ∀ x, a • x ∈ P) {x : ∀ i, M i} (hx : ∀ i ∈ S, x i = 0) : x ∈ P := by
  -- `x` is `a • y` for some `y`: coordinatewise, `x i = 0 = a i • 0` on `S` and `ha` off `S`;
  -- `Pi.map (a i • ·) y` is `a • y` by definition of the coordinatewise action.
  obtain ⟨y, rfl⟩ : x ∈ Set.range (Pi.map fun i (m : M i) ↦ a i • m) := by
    rw [Set.range_piMap]
    intro i _
    by_cases hi : i ∈ S
    · exact ⟨0, (smul_zero (a i)).trans (hx i hi).symm⟩
    · exact ha i hi (x i)
  exact hP y

/-- The additive subgroup underlying the product of the `p i` is the product of the additive
subgroups underlying the `p i`. -/
@[simp]
theorem toAddSubgroup_piRing {R : ι → Type*} {M : ι → Type*} [∀ i, Ring (R i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] (p : ∀ i, Submodule (R i) (M i)) :
    (piRing p).toAddSubgroup = AddSubgroup.pi Set.univ fun i ↦ (p i).toAddSubgroup :=
  (rfl)

end TauCeti
