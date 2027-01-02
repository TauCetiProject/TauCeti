/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Geometry.Convex.Cone.Dual
public import TauCeti.Algebra.Jordan.AssociativeForm
public import TauCeti.Algebra.Jordan.Euclidean
public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.Quadratic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Order.Invertible
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# The cone of squares of a Euclidean Jordan algebra

The squares of a finite-dimensional formally real Jordan algebra over an ordered real closed
field form a salient convex cone. Pairing against this cone tests membership for every
positive definite associative form. In particular, this applies to the multiplication
trace form `traceForm K`, with no normalization by the rank.

* `mem_squareCone` expresses membership using `IsSquare`.
* `associativeForm_nonneg_of_isIdempotentElem` gives Peirce positivity for squares.
  Its equality case for positive definite forms detects membership in the zero space.
* `mul_eq_right_of_add_sub_mem_squareCone` locates midpoint displacements in the one space.
* `IsCompleteSystem.sum_smul_mem_squareCone_iff` tests the signs in any complete expansion, and
  `isSquare_iff_forall_mem_spectralEigenvalues_nonneg` tests membership without choosing an
  expansion.
* `mem_squareCone_iff_forall_form_nonneg` and `mem_squareCone_iff_forall_form_mul_nonneg`
  give dual and operator tests without a choice of topology.
* `squareConvexCone` and `squareConePartialOrder` bundle the cone and its order. Use
  `letI := squareConePartialOrder K J` to work with inequalities locally.
* `squareConeLe_spectralMap_iff` compares two functions of one element on its eigenvalues. With
  one of them constant, comparison with `r • 1` is a bound on the eigenvalues.
* `IsCompleteSystem.isLeast_sum_filter_ne_zero` identifies the support in that order.
  The formula also applies to signed expansions and the empty expansion of the zero algebra.

The spectral input is `spectralResolution`. The Peirce projections and `posDef_traceForm`
give the coefficient tests. The cone and order use Mathlib's `PointedCone.dual` and
`ConvexCone.toPartialOrder`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Theorem III.2.1.
* B. F. Lourenço, *Amenable cones: error bounds without constraint qualifications*,
  Proposition 31, for the relation between supports and faces.
-/

public section

namespace TauCeti.Jordan

/-! ## Squares and spectral sums -/

/-- The set of single squares. In a Euclidean Jordan algebra this is a convex cone. -/
def squareCone (J : Type*) [Mul J] : Set J := {x | IsSquare x}

@[simp]
theorem mem_squareCone {J : Type*} [Mul J] {x : J} : x ∈ squareCone J ↔ IsSquare x := Iff.rfl

/-- An idempotent is its own square root. -/
theorem _root_.IsIdempotentElem.mem_squareCone {J : Type*} [Mul J] {p : J}
    (hp : IsIdempotentElem p) : p ∈ squareCone J :=
  TauCeti.Jordan.mem_squareCone.mpr ⟨p, hp.eq.symm⟩

/-- A square scalar acts on the set of squares whenever multiplication respects scalars. -/
theorem _root_.IsSquare.smul_mem_squareCone {R J : Type*} [Mul R] [Mul J] [SMul R J]
    [IsScalarTower R R J] [SMulCommClass R J J] [IsScalarTower R J J]
    {r : R} (hr : IsSquare r) {x : J} (hx : x ∈ squareCone J) : r • x ∈ squareCone J := by
  obtain ⟨s, rfl⟩ := hr
  obtain ⟨y, rfl⟩ := mem_squareCone.mp hx
  exact mem_squareCone.mpr ⟨s • y, (smul_mul_smul_comm s y s y).symm⟩

/-- Salience needs only formal reality, even if the squares are not closed under addition. -/
theorem eq_zero_of_mem_squareCone_of_neg_mem {J : Type*} [NonUnitalNonAssocRing J]
    [IsFormallyReal J] {x : J} (hx : x ∈ squareCone J) (hnx : -x ∈ squareCone J) : x = 0 :=
  IsFormallyReal.eq_zero_of_isSumSq_of_isSumSq_neg
    (mem_squareCone.mp hx).isSumSq (mem_squareCone.mp hnx).isSumSq

/-- Square coefficients on a complete system give a single square, even over a semiring. -/
theorem IsCompleteSystem.sum_smul_mem_squareCone_of_isSquare {ι R J : Type*} [Fintype ι]
    [Semiring R] [NonAssocSemiring J] [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]
    {p : ι → J} (hp : IsCompleteSystem p) {a : ι → R} (ha : ∀ i, IsSquare (a i)) :
    ∑ i, a i • p i ∈ squareCone J := by
  choose b hb using fun i ↦ (ha i).exists_mul_self
  refine mem_squareCone.mpr ⟨∑ i, b i • p i, ?_⟩
  simp only [hp.sum_smul_mul_sum_smul, hb]

/-! ## Peirce positivity and faces -/

section Positivity

variable {K J : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  {B : J →ₗ[K] J →ₗ[K] K}

/-- A positive semidefinite associative form pairs an idempotent nonnegatively with any square. -/
theorem associativeForm_nonneg_of_isIdempotentElem
    (hB : ∀ a b c, B (a * b) c = B b (a * c)) (hn : ∀ z, 0 ≤ B z z)
    {p x : J} (hp : IsIdempotentElem p) (hx : x ∈ squareCone J) : 0 ≤ B p x := by
  obtain ⟨y, rfl⟩ := mem_squareCone.mp hx
  rw [associativeForm_mul_self_of_isIdempotentElem hB hp, smul_eq_mul]
  exact add_nonneg (hn _) (mul_nonneg (invOf_nonneg.mpr zero_le_two) (hn _))

end Positivity

section Faces

variable {K J : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]

/-- Among squares, the orthogonal complement of an idempotent is its Peirce zero space. -/
theorem associativeForm_eq_zero_iff_mem_peirceSpace_zero
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    {B : J →ₗ[K] J →ₗ[K] K} (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {p x : J} (hp : IsIdempotentElem p) (hx : x ∈ squareCone J) :
    B p x = 0 ↔ x ∈ peirceSpace K p 0 := by
  constructor
  · obtain ⟨y, rfl⟩ := mem_squareCone.mp hx
    intro h
    have hy := (associativeForm_mul_self_eq_zero_iff_mem_peirceSpace_zero hB hpos hp y).mp h
    exact mul_mem_peirceSpace_of_mem_zero hp.eq hy hy
  · intro hy
    simpa only [hp.eq, mem_peirceSpace.mp hy, zero_smul, map_zero] using hB p p x

variable [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  {B : J →ₗ[K] J →ₗ[K] K}

/-- A square pairs to zero with the complementary idempotent exactly in the one space. -/
theorem associativeForm_one_sub_eq_zero_iff_mem_peirceSpace_one
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {p x : J} (hp : IsIdempotentElem p) (hx : x ∈ squareCone J) :
    B (1 - p) x = 0 ↔ x ∈ peirceSpace K p 1 := by
  rw [associativeForm_eq_zero_iff_mem_peirceSpace_zero hB hpos hp.one_sub hx,
    peirceSpace_one_sub, sub_zero]

/-- If a sum of two squares belongs to the one space, both summands belong to it. -/
theorem mem_peirceSpace_one_of_add_mem (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {c x y : J} (hc : IsIdempotentElem c) (hx : x ∈ squareCone J) (hy : y ∈ squareCone J)
    (hxy : x + y ∈ peirceSpace K c 1) :
    x ∈ peirceSpace K c 1 ∧ y ∈ peirceSpace K c 1 := by
  have hzero : x + y ∈ peirceSpace K (1 - c) 0 := by
    rwa [peirceSpace_one_sub, sub_zero]
  have hmul : (1 - c) * (x + y) = 0 := (mem_peirceSpace.mp hzero).trans (zero_smul K _)
  have hsum : B (1 - c) (x + y) = 0 := by
    simpa only [mul_one, hmul, map_zero] using hB (1 - c) 1 (x + y)
  have hn := fun {z : J} (hz : z ∈ squareCone J) ↦
    associativeForm_nonneg_of_isIdempotentElem hB hpos.nonneg hc.one_sub hz
  rw [← associativeForm_one_sub_eq_zero_iff_mem_peirceSpace_one hB hpos hc hx,
    ← associativeForm_one_sub_eq_zero_iff_mem_peirceSpace_one hB hpos hc hy,
    ← add_eq_zero_iff_of_nonneg_left (hn hx) (hn hy), ← map_add]
  exact hsum

/-- If an idempotent is the midpoint of two squares, their displacement lies
in its Peirce one-space. -/
theorem mul_eq_right_of_add_sub_mem_squareCone (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {p y : J} (hp : IsIdempotentElem p) (h₁ : p + y ∈ squareCone J)
    (h₂ : p - y ∈ squareCone J) : p * y = y := by
  have hm : p + y + (p - y) ∈ peirceSpace K p 1 := by
    rw [mem_peirceSpace, one_smul, mul_add, mul_add, mul_sub, hp.eq]
    abel
  have h := (mem_peirceSpace_one_of_add_mem hB hpos hp h₁ h₂ hm).1
  simpa only [mem_peirceSpace, one_smul, mul_add, hp.eq, add_right_inj] using h

end Faces

attribute [local instance] IsScalarTower.of_commMagma

/-! ## Coefficients, self-duality and the quadratic test -/

section Spectral

variable {ι K J : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [IsRealClosed K] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  {p : ι → J} {B : J →ₗ[K] J →ₗ[K] K}

/-- A complete expansion is a square exactly when every coefficient is nonnegative.
Given a positive definite associative form, this needs no dimension bound. -/
theorem IsCompleteSystem.sum_smul_mem_squareCone_iff_of_associativeForm (hp : IsCompleteSystem p)
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) (a : ι → K) :
    ∑ i, a i • p i ∈ squareCone J ↔ ∀ i, 0 ≤ a i := by
  refine ⟨fun hx i ↦ hp.nonneg_of_associativeForm_sum_smul_nonneg hB hpos ?_,
    fun ha ↦ hp.sum_smul_mem_squareCone_of_isSquare fun i ↦ .of_nonneg (ha i)⟩
  exact associativeForm_nonneg_of_isIdempotentElem hB hpos.nonneg (hp.isIdempotentElem i) hx

variable [Module.Finite K J]

/-- In a formally real algebra the signs in any complete expansion test membership. -/
theorem IsCompleteSystem.sum_smul_mem_squareCone_iff [IsFormallyReal J]
    (hp : IsCompleteSystem p) (a : ι → K) :
    ∑ i, a i • p i ∈ squareCone J ↔ ∀ i, 0 ≤ a i :=
  hp.sum_smul_mem_squareCone_iff_of_associativeForm (traceForm_assoc K) (posDef_traceForm K) a

/-- The squares are exactly the nonnegative combinations of complete systems. -/
theorem mem_squareCone_iff_exists_nonneg_spectral (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {J : Type*} [NonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] {x : J} :
    x ∈ squareCone J ↔ ∃ (n : ℕ) (p : Fin n → J) (a : Fin n → K),
      IsCompleteSystem p ∧ (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • p i := by
  constructor
  · intro hx
    obtain ⟨n, p, a, hp, -, rfl⟩ := spectralResolution K x
    exact ⟨n, p, a, hp, (hp.sum_smul_mem_squareCone_iff a).mp hx, rfl⟩
  · rintro ⟨_, _, _, hp, ha, rfl⟩
    exact (hp.sum_smul_mem_squareCone_iff _).mpr ha

/-- A positive semidefinite associative form pairs any two squares nonnegatively. -/
theorem associativeForm_nonneg_of_mem_squareCone [IsFormallyReal J]
    (hB : ∀ a b c, B (a * b) c = B b (a * c)) (hn : ∀ z, 0 ≤ B z z)
    {x y : J} (hx : x ∈ squareCone J) (hy : y ∈ squareCone J) : 0 ≤ B x y := by
  obtain ⟨n, p, a, hp, ha, rfl⟩ := (mem_squareCone_iff_exists_nonneg_spectral K).mp hx
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (ha i)
    (associativeForm_nonneg_of_isIdempotentElem hB hn (hp.isIdempotentElem i) hy)

/-- Self-duality for any positive definite associative form, including the multiplication trace. -/
theorem mem_squareCone_iff_forall_form_nonneg (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) {y : J} :
    y ∈ squareCone J ↔ ∀ x ∈ squareCone J, 0 ≤ B x y := by
  have : IsFormallyReal J := (formallyReal_iff_exists_associativeForm K).mpr
    ⟨B, associativeForm_comm hB, hpos, hB⟩
  refine ⟨fun hy x hx ↦ associativeForm_nonneg_of_mem_squareCone hB hpos.nonneg hx hy,
    fun h ↦ ?_⟩
  obtain ⟨n, p, a, hp, -, rfl⟩ := spectralResolution K y
  refine (hp.sum_smul_mem_squareCone_iff a).mpr fun i ↦ ?_
  exact hp.nonneg_of_associativeForm_sum_smul_nonneg hB hpos
    (h (p i) (hp.isIdempotentElem i).mem_squareCone)

/-- The algebraic dual of the set of squares has exactly the squares as its elements. -/
theorem coe_dual_squareCone (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) :
    (PointedCone.dual B (squareCone J) : Set J) = squareCone J := by
  ext y
  rw [SetLike.mem_coe, PointedCone.mem_dual, mem_squareCone_iff_forall_form_nonneg hB hpos]

/-- Left multiplication by an element is positive semidefinite exactly for squares. -/
theorem mem_squareCone_iff_forall_form_mul_nonneg (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) {y : J} :
    y ∈ squareCone J ↔ ∀ z : J, 0 ≤ B (y * z) z := by
  rw [mem_squareCone_iff_forall_form_nonneg hB hpos]
  have he (z : J) : B (z * z) y = B (y * z) z :=
    (associativeForm_comm hB _ _).trans (associativeForm_mul_self hB y z)
  constructor
  · intro h z
    rw [← he]
    exact h _ (mem_squareCone.mpr (.mul_self z))
  · intro h x hx
    obtain ⟨z, rfl⟩ := mem_squareCone.mp hx
    rw [he]
    exact h z

end Spectral

/-! ## Convexity and order -/

section Relation

/-- The difference relation on any type with subtraction and multiplication.
It is a partial order on a Euclidean Jordan algebra. -/
def squareConeLe {J : Type*} [Sub J] [Mul J] (x y : J) : Prop := y - x ∈ squareCone J

@[simp]
theorem squareConeLe_iff {J : Type*} [Sub J] [Mul J] {x y : J} :
    squareConeLe x y ↔ y - x ∈ squareCone J := Iff.rfl

/-- The difference relation is reflexive since zero is a square. -/
@[refl]
theorem squareConeLe.refl {J : Type*} [NonUnitalNonAssocRing J] (x : J) : squareConeLe x x := by
  simp

/-- Formal reality suffices for antisymmetry of the difference relation. -/
theorem squareConeLe.antisymm {J : Type*} [NonUnitalNonAssocRing J] [IsFormallyReal J]
    {x y : J} (hxy : squareConeLe x y) (hyx : squareConeLe y x) : x = y := by
  apply sub_eq_zero.mp
  exact eq_zero_of_mem_squareCone_of_neg_mem (squareConeLe_iff.mp hyx)
    (by rw [neg_sub]; exact squareConeLe_iff.mp hxy)

/-- Translation preserves the difference relation. -/
theorem squareConeLe.add_left {J : Type*} [AddGroup J] [Mul J] {x y : J}
    (h : squareConeLe x y) (z : J) : squareConeLe (x + z) (y + z) := by
  rwa [squareConeLe_iff, add_sub_add_right_eq_sub, ← squareConeLe_iff]

/-- Scaling by a square preserves the difference relation. -/
theorem squareConeLe.smul {R J : Type*} [Monoid R] [AddGroup J] [Mul J]
    [DistribMulAction R J] [SMulCommClass R J J] [IsScalarTower R J J] {x y : J}
    (h : squareConeLe x y) {r : R} (hr : IsSquare r) : squareConeLe (r • x) (r • y) := by
  rw [squareConeLe_iff, ← smul_sub]
  exact hr.smul_mem_squareCone (squareConeLe_iff.mp h)

/-- Absorption of one idempotent by another makes their difference a square. -/
theorem _root_.IsIdempotentElem.squareConeLe_of_mul_eq_right {J : Type*}
    [NonUnitalNonAssocCommRing J] {q c : J}
    (hq : IsIdempotentElem q) (hc : IsIdempotentElem c) (hcq : c * q = q) :
    squareConeLe q c :=
  squareConeLe_iff.mpr (hq.sub hc ((mul_comm _ _).trans hcq) hcq).mem_squareCone

end Relation

section Cone

variable (K J : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J]

variable {K J} in
/-- Pairing against every square detects the difference relation. -/
theorem squareConeLe_iff_forall_form_le {B : J →ₗ[K] J →ₗ[K] K}
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) {x y : J} :
    squareConeLe x y ↔ ∀ z ∈ squareCone J, B z x ≤ B z y := by
  rw [squareConeLe_iff, mem_squareCone_iff_forall_form_nonneg hB hpos]
  simp only [map_sub, sub_nonneg]

variable [IsFormallyReal J]

/-- The convex cone of squares, realized as the dual for the multiplication trace. -/
noncomputable def squareConvexCone : ConvexCone K J :=
  (PointedCone.dual (traceForm K) (squareCone J)).toConvexCone.copy (squareCone J)
    (coe_dual_squareCone (traceForm_assoc K) (posDef_traceForm K)).symm

variable {K J} in
@[simp]
theorem mem_squareConvexCone {x : J} : x ∈ squareConvexCone K J ↔ x ∈ squareCone J := Iff.rfl

variable {K J} in
@[simp, norm_cast]
theorem coe_squareConvexCone : (squareConvexCone K J : Set J) = squareCone J :=
  Set.ext fun _ ↦ mem_squareConvexCone

/-- This cone contains zero. -/
theorem pointed_squareConvexCone : (squareConvexCone K J).Pointed :=
  mem_squareConvexCone.mpr (mem_squareCone.mpr .zero)

/-- The only square whose negative is a square is zero. -/
theorem salient_squareConvexCone : (squareConvexCone K J).Salient := by
  intro x hx hne hnx
  exact hne (eq_zero_of_mem_squareCone_of_neg_mem
    (mem_squareConvexCone.mp hx) (mem_squareConvexCone.mp hnx))

variable {J} in
include K in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The set of single squares is closed under addition. -/
theorem add_mem_squareCone {x y : J} (hx : x ∈ squareCone J) (hy : y ∈ squareCone J) :
    x + y ∈ squareCone J := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  rw [← mem_squareConvexCone (K := K)] at hx hy ⊢
  exact add_mem hx hy

variable {J} in
include K in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The difference relation is transitive by closure of squares under addition. -/
theorem squareConeLe.trans {x y z : J} (hxy : squareConeLe x y) (hyz : squareConeLe y z) :
    squareConeLe x z := by
  rw [squareConeLe_iff, ← sub_add_sub_cancel z y x]
  exact add_mem_squareCone K (squareConeLe_iff.mp hyz) (squareConeLe_iff.mp hxy)

variable {J} in
include K in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every sum of squares is a single square. -/
theorem isSumSq_iff_mem_squareCone {x : J} : IsSumSq x ↔ x ∈ squareCone J := by
  refine ⟨fun h ↦ ?_, fun hx ↦ (mem_squareCone.mp hx).isSumSq⟩
  induction h using IsSumSq.rec' with
  | zero => simp
  | sq_add hx _ ih => exact add_mem_squareCone K (mem_squareCone.mpr hx) ih

/-- The partial order with positive cone the squares. Install this locally to use `≤`. -/
@[instance_reducible]
noncomputable def squareConePartialOrder : PartialOrder J :=
  (squareConvexCone K J).toPartialOrder (pointed_squareConvexCone K J)
    (salient_squareConvexCone K J)

variable {K J} in
theorem squareConePartialOrder_le_iff {x y : J} :
    @LE.le J (squareConePartialOrder K J).toLE x y ↔ squareConeLe x y := by
  -- The relation field of ConvexCone.toPartialOrder tests the difference in the bundled cone.
  exact (mem_squareConvexCone (K := K)).trans squareConeLe_iff.symm

variable {K J} in
/-- The nonnegative elements of the square-cone order are exactly the squares. -/
theorem squareConePartialOrder_nonneg_iff {x : J} :
    @LE.le J (squareConePartialOrder K J).toLE 0 x ↔ x ∈ squareCone J := by
  rw [squareConePartialOrder_le_iff, squareConeLe_iff, sub_zero]

/-- The square-cone order respects addition. -/
theorem isOrderedAddMonoid_squareConePartialOrder :
    letI := squareConePartialOrder K J
    IsOrderedAddMonoid J :=
  (squareConvexCone K J).to_isOrderedAddMonoid (pointed_squareConvexCone K J)
    (salient_squareConvexCone K J)

/-- The square-cone order respects nonnegative scalar multiplication. -/
theorem isOrderedModule_squareConePartialOrder :
    letI := squareConePartialOrder K J
    IsOrderedModule K J := by
  let _ := squareConePartialOrder K J
  have := isOrderedAddMonoid_squareConePartialOrder K J
  apply ((squareConvexCone K J).toPointedCone (pointed_squareConvexCone K J)).to_isOrderedModule
  intro x y
  rw [squareConePartialOrder_le_iff, squareConeLe_iff, ConvexCone.mem_toPointedCone,
    mem_squareConvexCone]

variable {J} in
include K in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Idempotents are ordered exactly by absorption. -/
theorem _root_.IsIdempotentElem.squareConeLe_iff_mul_eq_right {q c : J} (hq : IsIdempotentElem q)
    (hc : IsIdempotentElem c) : squareConeLe q c ↔ c * q = q := by
  refine ⟨fun h ↦ ?_, hq.squareConeLe_of_mul_eq_right hc⟩
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have hm : q + (c - q) ∈ peirceSpace K c 1 := by
    rw [add_sub_cancel, mem_peirceSpace, one_smul, hc.eq]
  have hq' := (mem_peirceSpace_one_of_add_mem (traceForm_assoc K) (posDef_traceForm K)
    hc hq.mem_squareCone (squareConeLe_iff.mp h) hm).1
  exact (mem_peirceSpace.mp hq').trans (one_smul K q)

variable {J} in
include K in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Two idempotents have sum at most one precisely when they are orthogonal. -/
theorem _root_.IsIdempotentElem.add_squareConeLe_one_iff {p q : J}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    squareConeLe (p + q) 1 ↔ p * q = 0 := by
  rw [squareConeLe_iff, ← sub_sub, ← squareConeLe_iff,
    hq.squareConeLe_iff_mul_eq_right K hp.one_sub, sub_mul, one_mul, sub_eq_self]

end Cone

section Eigenvalues

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J]
  [IsFormallyReal J] {x : J} {r : K}

/-- Two functions of `x` compare in the square-cone order exactly as they compare on the
eigenvalues of `x`. -/
theorem squareConeLe_spectralMap_iff {f g : K → K} :
    squareConeLe (spectralMap K f x) (spectralMap K g x) ↔
      ∀ μ ∈ spectralEigenvalues K x, f μ ≤ g μ := by
  rw [squareConeLe_iff, mem_squareCone, ← spectralMap_sub,
    isSquare_iff_forall_mem_spectralEigenvalues_nonneg (K := K)]
  simp

/-- An element lies below `r • 1` exactly when none of its eigenvalues exceeds `r`. -/
theorem squareConeLe_smul_one_iff :
    squareConeLe x (r • (1 : J)) ↔ ∀ μ ∈ spectralEigenvalues K x, μ ≤ r := by
  simpa only [spectralMap_id, spectralMap_const, id_eq] using
    squareConeLe_spectralMap_iff (x := x) (f := id) (g := fun _ ↦ r)

/-- An element lies above `r • 1` exactly when all its eigenvalues are at least `r`. -/
theorem smul_one_squareConeLe_iff :
    squareConeLe (r • (1 : J)) x ↔ ∀ μ ∈ spectralEigenvalues K x, r ≤ μ := by
  simpa only [spectralMap_id, spectralMap_const, id_eq] using
    squareConeLe_spectralMap_iff (x := x) (f := fun _ ↦ r) (g := id)

/-- An element lies between `-(r • 1)` and `r • 1` exactly when all its eigenvalues have absolute
value at most `r`. -/
theorem neg_smul_one_squareConeLe_and_squareConeLe_smul_one_iff :
    squareConeLe (-(r • (1 : J))) x ∧ squareConeLe x (r • (1 : J)) ↔
      ∀ μ ∈ spectralEigenvalues K x, |μ| ≤ r := by
  rw [← neg_smul, smul_one_squareConeLe_iff, squareConeLe_smul_one_iff]
  simp only [abs_le, forall₂_and]

end Eigenvalues

/-! ## Orthogonality and support -/

/-- A nonnegative linear combination of idempotents pairs to zero with a square exactly when
every idempotent with nonzero coefficient annihilates that square. -/
theorem associativeForm_sum_smul_eq_zero_iff {ι K J : Type*} [Fintype ι]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    {p : ι → J} (hp : ∀ i, IsIdempotentElem (p i)) {B : J →ₗ[K] J →ₗ[K] K}
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {a : ι → K} (ha : ∀ i, 0 ≤ a i) {y : J} (hy : y ∈ squareCone J) :
    B (∑ i, a i • p i) y = 0 ↔ ∀ i, a i ≠ 0 → p i * y = 0 := by
  have hn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ a i * B (p i) y :=
    mul_nonneg (ha i)
      (associativeForm_nonneg_of_isIdempotentElem hB hpos.nonneg (hp i) hy)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, or_iff_not_imp_left,
    associativeForm_eq_zero_iff_mem_peirceSpace_zero hB hpos (hp _) hy,
    mem_peirceSpace, zero_smul]

section Orthogonality

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J]
  {B : J →ₗ[K] J →ₗ[K] K}

/-- If a square is orthogonal to another square, both the first square and its root
annihilate the second. This holds for every choice of root. -/
theorem mul_eq_zero_and_mul_self_mul_eq_zero_of_associativeForm_eq_zero
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {u y : J} (hy : y ∈ squareCone J) (h : B (u * u) y = 0) :
    u * y = 0 ∧ u * u * y = 0 := by
  have : IsFormallyReal J := (formallyReal_iff_exists_associativeForm K).mpr
    ⟨B, associativeForm_comm hB, hpos, hB⟩
  obtain ⟨n, p, a, hp, -, rfl⟩ := spectralResolution K u
  rw [hp.sum_smul_mul_sum_smul] at h ⊢
  have hz := (associativeForm_sum_smul_eq_zero_iff hp.isIdempotentElem hB hpos
    (fun i ↦ mul_self_nonneg (a i)) hy).mp h
  have kill (b : Fin n → K) (hb : ∀ i, a i = 0 → b i = 0) : (∑ i, b i • p i) * y = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_mul_assoc]
    by_cases hi : a i = 0
    · rw [hb i hi, zero_smul]
    · rw [hz i (mul_ne_zero hi hi), smul_zero]
  exact ⟨kill a fun _ h ↦ h, kill _ fun i hi ↦ by simp [hi]⟩

/-- On the cone, orthogonality for a positive definite associative form is equivalent to
vanishing of the Jordan product. -/
theorem associativeForm_eq_zero_iff_mul_eq_zero_of_mem_squareCone
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {x y : J} (hx : x ∈ squareCone J) (hy : y ∈ squareCone J) :
    B x y = 0 ↔ x * y = 0 := by
  constructor
  · obtain ⟨u, rfl⟩ := mem_squareCone.mp hx
    exact fun h ↦ (mul_eq_zero_and_mul_self_mul_eq_zero_of_associativeForm_eq_zero hB hpos hy h).2
  · intro h
    simpa only [mul_one, h, map_zero] using hB x 1 y

/-- Every square root of an element orthogonal to a square annihilates that square
under the quadratic representation. -/
theorem quadratic_apply_eq_zero_of_associativeForm_mul_self_eq_zero
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {u y : J} (hy : y ∈ squareCone J) (h : B (u * u) y = 0) : quadratic K u y = 0 := by
  obtain ⟨hu, hs⟩ :=
    mul_eq_zero_and_mul_self_mul_eq_zero_of_associativeForm_eq_zero hB hpos hy h
  simp only [quadratic_apply, hu, hs, mul_zero, smul_zero, sub_zero]

end Orthogonality

section Support

variable {ι K J : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [IsRealClosed K] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  [Module.Finite K J] [IsFormallyReal J] {p : ι → J}

/-- The sum of the idempotents with nonzero coefficients is the least idempotent fixing
the expansion. For a square these are exactly the strictly positive coefficients.
Repeated coefficients and an empty system are allowed. -/
theorem IsCompleteSystem.isLeast_sum_filter_ne_zero (hp : IsCompleteSystem p) (a : ι → K) :
    letI := squareConePartialOrder K J
    IsLeast {c : J | IsIdempotentElem c ∧ c * (∑ i, a i • p i) = ∑ i, a i • p i}
      (∑ i with a i ≠ 0, p i) := by
  classical
  let _ := squareConePartialOrder K J
  have hs : IsIdempotentElem (∑ i with a i ≠ 0, p i) := hp.isIdempotentElem_sum _
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · rw [Finset.sum_mul]
    simp_rw [hp.mul_sum_smul]
    exact Finset.sum_filter_of_ne fun _ _ h ↦ left_ne_zero_of_smul h
  · rintro c ⟨hc, hcx⟩
    rw [squareConePartialOrder_le_iff, hs.squareConeLe_iff_mul_eq_right K hc]
    -- Squaring puts even a signed expansion in the cone without changing its support.
    have hm : (∑ i, a i • p i) ∈ peirceSpace K c 1 := by
      rw [mem_peirceSpace, one_smul, hcx]
    have hsq := mul_mem_peirceSpace_of_mem_one hc.eq hm hm
    have hz := (associativeForm_one_sub_eq_zero_iff_mem_peirceSpace_one
      (traceForm_assoc K) (posDef_traceForm K) hc (mem_squareCone.mpr (.mul_self _))).mpr hsq
    rw [traceForm_comm, hp.sum_smul_mul_sum_smul] at hz
    have hkill := (associativeForm_sum_smul_eq_zero_iff hp.isIdempotentElem (traceForm_assoc K)
      (posDef_traceForm K) (fun i ↦ mul_self_nonneg (a i)) hc.one_sub.mem_squareCone).mp hz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hn := (Finset.mem_filter.mp hi).2
    have h := hkill i (mul_ne_zero hn hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact (mul_comm _ _).trans h.symm

/-- Every element has a unique least idempotent that fixes it in the cone order. -/
theorem existsUnique_isLeast_idempotent (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {J : Type*} [NonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] (x : J) :
    letI := squareConePartialOrder K J
    ∃! s : J, IsLeast {c : J | IsIdempotentElem c ∧ c * x = x} s := by
  let _ := squareConePartialOrder K J
  obtain ⟨n, p, a, hp, -, rfl⟩ := spectralResolution K x
  have h := hp.isLeast_sum_filter_ne_zero a
  exact ⟨_, h, fun _ ht ↦ ht.unique h⟩

end Support

end TauCeti.Jordan
