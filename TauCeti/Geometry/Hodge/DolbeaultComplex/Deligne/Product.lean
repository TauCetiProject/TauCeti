/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Algebra
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cone

/-!
# The product on the Deligne complexes of a real Dolbeault algebra

For a real Dolbeault algebra `A`, Burgos constructed a product
`D^n(A, p) × D^m(A, q) → D^{n+m}(A, p + q)` on its Deligne complexes, which satisfies the graded
Leibniz rule for the Deligne differentials and is graded commutative on the nose. For the
logarithmic Dolbeault algebra of a smooth complex variety it induces the cup product on real
Deligne–Beilinson cohomology.

We obtain it from a product on the Deligne cones `K(p) = fib(A_ℝ(p) ⊕ FᵖA → A)`: for
`x = (r, f, ω)` of degree `n` and `y = (r', f', ω')`,

`x ∪ y = (r r', f f', (ω (r' + f') + (-1) ^ n (r + f) ω') / 2)`

(`TauCeti.Hodge.deligneConeMul`). Its third coordinate is the average of those of Beilinson's two
products `∪₀` and `∪₁`, which in these coordinates are `ω f' + (-1) ^ n r ω'` and
`ω r' + (-1) ^ n f ω'`. Each of them satisfies the graded Leibniz rule for the cone differential,
and graded commutativity exchanges them, so their average satisfies the Leibniz rule and is graded
commutative. The product of `x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)` is the projection to
`D^{n+m}(A, p + q)` of the cone product of their images in the cones
(`TauCeti.Hodge.DolbeaultAlgebra.deligneMul`); since the inclusion and the projection are maps of
complexes, the Leibniz rule and graded commutativity pass to it. Write
`ρ(x) = π_Qbar d x - π_Q d x` for `x ∈ Dⁿ(A, p)` with `n < 2p`, where `π_Q` and `π_Qbar` project
onto the types `(r, s)` with `r < p ≤ s` and with `s < p ≤ r`; this is the first coordinate of
the image of `x` in the cone, and equals `2 π_p F^p d x` in Burgos's notation. Then the product is
given by Burgos's formulas: with `l = n + m` and `t = p + q`,

* `x • y = (-1) ^ n ρ(x) y + x ρ(y)` if `n < 2p` and `m < 2q`
  (`TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_lt`);
* `x • y = π_L (x y)` if `n < 2p`, `2q ≤ m` and `l < 2t`, where `π_L` projects onto the types
  `(r, s)` with `r, s < t` (`TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_le_of_lt`);
* `x • y = π_PP (ρ(x) y) + 2 π_t π_PP d π_Q (x y)` if `n < 2p`, `2q ≤ m` and `2t ≤ l`, where
  `π_PP` and `π_Q` project onto the types with `t ≤ r, s` and with `r < t ≤ s`
  (`TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_le_of_le`);
* `x • y = (-1) ^ n π_L (x y)` if `2p ≤ n`, `m < 2q` and `l < 2t`
  (`TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_le_of_lt_of_lt`);
* `x • y = π_PP (x ρ(y)) + (-1) ^ n 2 π_t π_PP d π_Q (x y)` if `2p ≤ n`, `m < 2q` and `2t ≤ l`
  (`TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_le_of_lt_of_le`);
* `x • y = x y` if `2p ≤ n` and `2q ≤ m` (`TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_le_of_le`).

The two formulas with `2p ≤ n` and `m < 2q` follow from the two before them by graded
commutativity. In the critical degrees `n = 2p - 1` and
`m = 2q - 1` the first formula reads `x • y = -∂x y + ∂bar x y + x ∂y - x ∂bar y`.

As for the Deligne complex and cone, the product is the restriction of a real-bilinear map on the
ambient space `A`.

## Main definitions

* `TauCeti.Hodge.deligneConeMul`: the product of the Deligne cones, on the ambient spaces.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneMul`: Burgos's product of the Deligne complexes, on the
  ambient space.

## Main results

* `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_mem`: the product carries
  `Dⁿ(A, p) × Dᵐ(A, q)` into `D^{n+m}(A, p + q)`.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneDiff_deligneMul`: the graded Leibniz rule
  `d_D (x • y) = d_D x • y + (-1) ^ n x • d_D y`.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_comm`: graded commutativity
  `y • x = (-1) ^ (n m) x • y`.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_two_mul_sub_one`: the formula in the critical
  degrees.
* `TauCeti.Hodge.DolbeaultComplex.Hom.map_deligneMul`: the product is natural for multiplicative
  morphisms.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneDiff_eq_zero_of_mul_eq`,
  `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_eq_left_of_mul_eq` and
  `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_eq_right_of_mul_eq`: a real multiplicative identity
  of type `(0, 0)` is a cocycle of `D(A, 0)` and a two-sided unit for the product.

## References

* A. A. Beilinson, *Higher regulators and values of L-functions*, J. Soviet Math. 30 (1985),
  for the products `∪₀` and `∪₁` on the cones.
* J. I. Burgos Gil, *Arithmetic Chow rings and Deligne–Beilinson cohomology*, J. Algebraic Geom.
  6 (1997), 335–377.
* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Definitions 5.13–5.14 and the formulas following them.
-/

public section

open TauCeti.DirectSum

namespace TauCeti.Hodge

universe u

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The product of the Deligne cones, on the ambient spaces: for `x = (r, f, ω)` of degree `n` and
`y = (r', f', ω')`, `x ∪ y = (r r', f f', (ω (r' + f') + (-1) ^ n (r + f) ω') / 2)`, the average
of Beilinson's two products `∪₀` and `∪₁`. It is real-bilinear; its Leibniz rule and graded
commutativity are `TauCeti.Hodge.DolbeaultAlgebra.deligneConeDiff_deligneConeMul` and
`TauCeti.Hodge.DolbeaultAlgebra.deligneConeMul_comm`. -/
noncomputable def deligneConeMul (n : ℤ) : A × A × A →ₗ[ℝ] A × A × A →ₗ[ℝ] A × A × A :=
  LinearMap.mk₂ ℝ (fun x y ↦ (x.1 * y.1, x.2.1 * y.2.1,
      (2⁻¹ : ℝ) • (x.2.2 * (y.1 + y.2.1) + n.negOnePow • ((x.1 + x.2.1) * y.2.2))))
    (fun x x' y ↦ by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, add_mul, smul_add]
      abel)
    (fun c x y ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, ← smul_add]
      rw [smul_comm n.negOnePow c, ← smul_add, smul_comm])
    (fun x y y' ↦ by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add]
      abel)
    (fun c x y ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_add]
      rw [smul_comm n.negOnePow c, ← smul_add, smul_comm])

/-- The product of the Deligne cones is
`(r, f, ω) ∪ (r', f', ω') = (r r', f f', (ω (r' + f') + (-1) ^ n (r + f) ω') / 2)`. -/
@[simp]
theorem deligneConeMul_apply (n : ℤ) (x y : A × A × A) :
    deligneConeMul n x y = (x.1 * y.1, x.2.1 * y.2.1,
      (2⁻¹ : ℝ) • (x.2.2 * (y.1 + y.2.1) + n.negOnePow • ((x.1 + x.2.1) * y.2.2))) :=
  (rfl)

namespace DolbeaultAlgebra

variable {𝒜 : ℤ × ℤ → Submodule ℂ A} (X : DolbeaultAlgebra 𝒜)

/-- Decide membership of types `(r, s)` in regions cut out by linear inequalities, after unfolding
the membership in the regions and their sums. The same local macro serves the Deligne cone in
`TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cone`; local macros cannot be shared. -/
local macro "region_omega" : tactic =>
  `(tactic| (intros; simp only [Set.mem_union, Set.mem_ofPred_eq, Prod.fst_swap,
    Prod.snd_swap, Prod.fst_add, Prod.snd_add] at *; omega))

/-! ### The product of the Deligne cones -/

section Cone

variable {X}

/-- The product of the Deligne cones carries `Kⁿ(p) × Kᵐ(q)` into `K^{n+m}(p + q)`. -/
theorem deligneConeMul_mem [SetLike.GradedMul 𝒜] {p q n m : ℤ} {x y : A × A × A}
    (hx : x ∈ X.deligneConePiece p n) (hy : y ∈ X.deligneConePiece q m) :
    deligneConeMul n x y ∈ X.deligneConePiece (p + q) (n + m) := by
  obtain ⟨hr, hf, hω⟩ := DolbeaultComplex.mem_deligneConePiece.1 hx
  obtain ⟨hr', hf', hω'⟩ := DolbeaultComplex.mem_deligneConePiece.1 hy
  have hrf := add_mem (DolbeaultComplex.mem_twistPiece.1 hr).1
    (DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece p n hf)
  have hrf' := add_mem (DolbeaultComplex.mem_twistPiece.1 hr').1
    (DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece q m hf')
  have h₁ := DolbeaultComplex.mul_mem_totalPiece hω hrf'
  have h₂ := DolbeaultComplex.mul_mem_totalPiece hrf hω'
  rw [show n - 1 + m = n + m - 1 by ring] at h₁
  rw [show n + (m - 1) = n + m - 1 by ring] at h₂
  refine DolbeaultComplex.mem_deligneConePiece.2 ⟨mul_mem_twistPiece hr hr',
    DolbeaultComplex.mul_mem_hodgeFiltrationPiece hf hf', ?_⟩
  rw [deligneConeMul_apply]
  exact Submodule.smul_mem _ _ (add_mem h₁ (Submodule.smul_of_tower_mem _ _ h₂))

/-- The graded Leibniz rule for the product of the Deligne cones:
`D (x ∪ y) = D x ∪ y + (-1) ^ n x ∪ D y` for `x` of degree `n`. -/
theorem deligneConeDiff_deligneConeMul {p n : ℤ} {x : A × A × A}
    (hx : x ∈ X.deligneConePiece p n) (y : A × A × A) :
    X.deligneConeDiff (deligneConeMul n x y) =
      deligneConeMul (n + 1) (X.deligneConeDiff x) y +
        n.negOnePow • deligneConeMul n x (X.deligneConeDiff y) := by
  obtain ⟨hr, hf, hω⟩ := DolbeaultComplex.mem_deligneConePiece.1 hx
  have hr := (DolbeaultComplex.mem_twistPiece.1 hr).1
  have hf := DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece p n hf
  have hω₁ := X.d_mul_of_mem_totalPiece hω (y.1 + y.2.1)
  have hrf := X.d_mul_of_mem_totalPiece (add_mem hr hf) y.2.2
  simp only [DolbeaultComplex.deligneConeDiff_apply, deligneConeMul_apply, Prod.mk_add_mk,
    Prod.smul_mk, Prod.mk.injEq]
  refine ⟨X.d_mul_of_mem_totalPiece hr y.1, X.d_mul_of_mem_totalPiece hf y.2.1, ?_⟩
  rw [map_add] at hω₁ hrf
  rw [Int.negOnePow_sub, Int.negOnePow_one] at hω₁
  rw [Int.negOnePow_succ, LinearMap.map_smul_of_tower, map_add, map_zsmul_unit, hω₁, hrf]
  rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    simp only [h, one_smul, mul_one, mul_neg, Units.neg_smul, neg_neg, mul_add,
      add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_neg] <;> module

/-- Graded commutativity of the product of the Deligne cones:
`y ∪ x = (-1) ^ (n m) x ∪ y` for `x` of degree `n` and `y` of degree `m`. -/
theorem deligneConeMul_comm {p q n m : ℤ} {x y : A × A × A}
    (hx : x ∈ X.deligneConePiece p n) (hy : y ∈ X.deligneConePiece q m) :
    deligneConeMul m y x = (n * m).negOnePow • deligneConeMul n x y := by
  obtain ⟨hr, hf, hω⟩ := DolbeaultComplex.mem_deligneConePiece.1 hx
  obtain ⟨hr', hf', hω'⟩ := DolbeaultComplex.mem_deligneConePiece.1 hy
  have hr := (DolbeaultComplex.mem_twistPiece.1 hr).1
  have hr' := (DolbeaultComplex.mem_twistPiece.1 hr').1
  have hf := DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece p n hf
  have hf' := DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece q m hf'
  have h₁ := X.mul_comm_of_mem_totalPiece (add_mem hr hf) hω'
  have h₂ := X.mul_comm_of_mem_totalPiece hω (add_mem hr' hf')
  rw [show n * (m - 1) = n * m - n by ring, Int.negOnePow_sub] at h₁
  rw [show (n - 1) * m = n * m - m by ring, Int.negOnePow_sub] at h₂
  simp only [deligneConeMul_apply, Prod.smul_mk, X.mul_comm_of_mem_totalPiece hr hr',
    X.mul_comm_of_mem_totalPiece hf hf', h₁, h₂, Prod.mk.injEq, true_and]
  rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    rcases Int.units_eq_one_or m.negOnePow with h' | h' <;>
    rcases Int.units_eq_one_or (n * m).negOnePow with h'' | h'' <;>
    simp only [h, h', h'', one_smul, Units.neg_smul, neg_neg, smul_add, smul_neg,
      mul_one, mul_neg] <;> module

end Cone

/-! ### The product of the Deligne complexes -/

section Deligne

variable [DirectSum.Decomposition 𝒜]

/-- Burgos's product of the Deligne complexes `Dⁿ(A, p) × Dᵐ(A, q) → D^{n+m}(A, p + q)` of a real
Dolbeault algebra, on the ambient space: the projection to the Deligne complex of the product of
the images in the Deligne cones. -/
noncomputable def deligneMul (p q n m : ℤ) : A →ₗ[ℝ] A →ₗ[ℝ] A :=
  ((deligneConeMul n).compl₁₂ ((X.deligneToConeMap p n).restrictScalars ℝ)
    ((X.deligneToConeMap q m).restrictScalars ℝ)).compr₂ (X.coneToDeligneMap (p + q) (n + m))

/-- The product of the Deligne complexes is the projection of the product of the Deligne cones. -/
theorem deligneMul_apply (p q n m : ℤ) (x y : A) :
    X.deligneMul p q n m x y = X.coneToDeligneMap (p + q) (n + m)
      (deligneConeMul n (X.deligneToConeMap p n x) (X.deligneToConeMap q m y)) :=
  (rfl)

variable {X}

/-- The product carries `Dⁿ(A, p) × Dᵐ(A, q)` into `D^{n+m}(A, p + q)`. -/
theorem deligneMul_mem [SetLike.GradedMul 𝒜] {p q n m : ℤ} {x y : A}
    (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n m x y ∈ X.delignePiece (p + q) (n + m) :=
  DolbeaultComplex.coneToDeligneMap_mem
    (deligneConeMul_mem (DolbeaultComplex.deligneToConeMap_mem hx)
      (DolbeaultComplex.deligneToConeMap_mem hy))

/-- The graded Leibniz rule for the product of the Deligne complexes:
`d_D (x • y) = d_D x • y + (-1) ^ n x • d_D y` for `x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)`. -/
theorem deligneDiff_deligneMul [SetLike.GradedMul 𝒜] {p q n m : ℤ} {x y : A}
    (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneDiff (p + q) (n + m) (X.deligneMul p q n m x y) =
      X.deligneMul p q (n + 1) m (X.deligneDiff p n x) y +
        n.negOnePow • X.deligneMul p q n (m + 1) x (X.deligneDiff q m y) := by
  have hx' := DolbeaultComplex.deligneToConeMap_mem hx
  have hy' := DolbeaultComplex.deligneToConeMap_mem hy
  rw [deligneMul_apply, ← DolbeaultComplex.coneToDeligneMap_deligneConeDiff
    (deligneConeMul_mem hx' hy'), deligneConeDiff_deligneConeMul hx',
    DolbeaultComplex.deligneConeDiff_deligneToConeMap hx,
    DolbeaultComplex.deligneConeDiff_deligneToConeMap hy, map_add, map_zsmul_unit,
    deligneMul_apply, deligneMul_apply, show n + 1 + m = n + m + 1 by ring,
    show n + (m + 1) = n + m + 1 by ring]

/-- Graded commutativity of the product of the Deligne complexes:
`y • x = (-1) ^ (n m) x • y` for `x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)`. -/
theorem deligneMul_comm {p q n m : ℤ} {x y : A} (hx : x ∈ X.delignePiece p n)
    (hy : y ∈ X.delignePiece q m) :
    X.deligneMul q p m n y x = (n * m).negOnePow • X.deligneMul p q n m x y := by
  rw [deligneMul_apply, deligneMul_apply, deligneConeMul_comm
    (DolbeaultComplex.deligneToConeMap_mem hx) (DolbeaultComplex.deligneToConeMap_mem hy),
    map_zsmul_unit, add_comm q p, add_comm m n]

/-! ### Burgos's formulas -/

section Formulas

variable [SetLike.GradedMul 𝒜]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [SetLike.GradedMul 𝒜] in
/-- The projection to `A_ℝ(p)` of `ρ(x) + 2 π_Qbar d x` is `2 ρ(x)`, for `x` in the real twist
`A_ℝ(p - 1)`, where `ρ(x) = π_Qbar d x - π_Q d x`. -/
private theorem twistProj_mixedDiff_add {p : ℤ} {x : A} (hx : x ∈ X.conj.twist (p - 1)) :
    X.conj.twistProj p ((supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x) -
        supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x)) +
          2 • supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x)) =
      2 • (supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x) -
        supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x)) := by
  rw [Conjugation.mem_twist] at hx
  have h₁ : X.conj.toEquiv (supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x)) =
      (p - 1).negOnePow • supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x) := by
    rw [X.conj_supportedProj (T := {i | i.1 < p ∧ p ≤ i.2}) (fun i ↦ by region_omega), X.conj_d,
      hx, map_zsmul_unit, map_zsmul_unit]
  have h₂ : X.conj.toEquiv (supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x)) =
      (p - 1).negOnePow • supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x) := by
    rw [X.conj_supportedProj (T := {i | p ≤ i.1 ∧ i.2 < p}) (fun i ↦ by region_omega), X.conj_d,
      hx, map_zsmul_unit, map_zsmul_unit]
  rw [Conjugation.twistProj_apply, map_add, map_sub, map_nsmul, h₁, h₂, Int.negOnePow_sub,
    Int.negOnePow_one]
  rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    simp only [h, mul_neg, mul_one, neg_neg, Units.neg_smul, one_smul, smul_add, smul_sub,
      smul_neg] <;> module

omit [SetLike.GradedMul 𝒜] in
/-- The computation behind `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_lt`: the projection
of the third coordinate of the cone product, for the images `(a, 2 b, x)` and `(a', 2 b', y)` of
`x ∈ A_ℝ(p - 1)` and `y ∈ A_ℝ(q - 1)` in the cones. -/
private theorem twistProj_supportedProj_deligneConeMul {p q : ℤ} {x y a b a' b' : A} (n : ℤ)
    (hx : x ∈ X.conj.twist (p - 1)) (hy : y ∈ X.conj.twist (q - 1))
    (ha : X.conj.twistProj p (a + 2 • b) = 2 • a) (ha' : X.conj.twistProj q (a' + 2 • b') = 2 • a')
    (hL : (2⁻¹ : ℝ) • (x * (a' + 2 • b') + n.negOnePow • ((a + 2 • b) * y)) ∈
      ⨆ i : {i : ℤ × ℤ | i.1 < p + q ∧ i.2 < p + q}, 𝒜 i) :
    X.conj.twistProj (p + q - 1) (supportedProj 𝒜 {i | i.1 < p + q ∧ i.2 < p + q}
      ((2⁻¹ : ℝ) • (x * (a' + 2 • b') + n.negOnePow • ((a + 2 • b) * y)))) =
      n.negOnePow • (a * y) + x * a' := by
  -- Multiplication by `x ∈ A_ℝ(p - 1)` and by `y ∈ A_ℝ(q - 1)` shifts the real projections.
  have e₁ := X.twistProj_mul_of_mem_twist_left hx q (a' + 2 • b')
  have e₂ := X.twistProj_mul_of_mem_twist_right hy p (a + 2 • b)
  rw [show p - 1 + q = p + q - 1 by ring, ha'] at e₁
  rw [show p + (q - 1) = p + q - 1 by ring, ha] at e₂
  rw [supportedProj_eq_self hL, LinearMap.map_smul_of_tower, map_add, map_zsmul_unit, e₁, e₂]
  rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    simp only [h, one_smul, Units.neg_smul, mul_smul_comm, smul_mul_assoc] <;> module

/-- Burgos's formula below both critical degrees: for `x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)` with
`n < 2p` and `m < 2q`, `x • y = (-1) ^ n ρ(x) y + x ρ(y)`, where `ρ(x) = π_Qbar d x - π_Q d x`
with `π_Q` and `π_Qbar` the projections onto the types `(r, s)` with `r < p ≤ s` and with
`s < p ≤ r`. -/
theorem deligneMul_of_lt_of_lt {p q n m : ℤ} {x y : A} (hn : n < 2 * p) (hm : m < 2 * q)
    (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n m x y =
      n.negOnePow • ((supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x) -
          supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x)) * y) +
        x * (supportedProj 𝒜 {i | q ≤ i.1 ∧ i.2 < q} (X.d y) -
          supportedProj 𝒜 {i | i.1 < q ∧ q ≤ i.2} (X.d y)) := by
  rw [DolbeaultComplex.mem_delignePiece_of_lt hn] at hx
  rw [DolbeaultComplex.mem_delignePiece_of_lt hm] at hy
  -- The vectors `x`, `y` have types `(r, s)` with `r, s < p` and `r, s < q`, so those of `d x`,
  -- `d y` and their projections satisfy `r, s ≤ p` and `r, s ≤ q`, and the products in the third
  -- coordinate of the cone product have types with `r, s < p + q`.
  have hxL := mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = n - 1 ∧ i.1 < p ∧ i.2 < p})
    (T := {i : ℤ × ℤ | i.1 < p ∧ i.2 < p}) (fun _ hi ↦ hi.2) hx.1
  have hyL := mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = m - 1 ∧ i.1 < q ∧ i.2 < q})
    (T := {i : ℤ × ℤ | i.1 < q ∧ i.2 < q}) (fun _ hi ↦ hi.2) hy.1
  have hdx := X.d_mem_iSup (T := {i : ℤ × ℤ | i.1 ≤ p ∧ i.2 ≤ p}) (by region_omega) hxL
  have hdy := X.d_mem_iSup (T := {i : ℤ × ℤ | i.1 ≤ q ∧ i.2 ≤ q}) (by region_omega) hyL
  have ha := add_mem (sub_mem (supportedProj_mem_iSup_of_mem (S := {i | p ≤ i.1 ∧ i.2 < p}) hdx)
    (supportedProj_mem_iSup_of_mem (S := {i | i.1 < p ∧ p ≤ i.2}) hdx))
    (nsmul_mem (supportedProj_mem_iSup_of_mem (S := {i | p ≤ i.1 ∧ i.2 < p}) hdx) 2)
  have ha' := add_mem (sub_mem (supportedProj_mem_iSup_of_mem (S := {i | q ≤ i.1 ∧ i.2 < q}) hdy)
    (supportedProj_mem_iSup_of_mem (S := {i | i.1 < q ∧ q ≤ i.2}) hdy))
    (nsmul_mem (supportedProj_mem_iSup_of_mem (S := {i | q ≤ i.1 ∧ i.2 < q}) hdy) 2)
  rw [deligneMul_apply, DolbeaultComplex.deligneToConeMap_of_lt hn,
    DolbeaultComplex.deligneToConeMap_of_lt hm, deligneConeMul_apply,
    DolbeaultComplex.coneToDeligneMap_of_lt (by omega)]
  dsimp only
  refine X.twistProj_supportedProj_deligneConeMul n hx.2 hy.2 (X.twistProj_mixedDiff_add hx.2)
    (X.twistProj_mixedDiff_add hy.2)
    (Submodule.smul_of_tower_mem _ _ (add_mem ?_ (Submodule.smul_of_tower_mem _ _ ?_)))
  · exact mul_mem_iSup (by region_omega) hxL ha'
  · exact mul_mem_iSup (by region_omega) ha hyL

/-- Burgos's formula in the critical degrees: for `x ∈ D^{2p-1}(A, p)` and
`y ∈ D^{2q-1}(A, q)`, `x • y = -∂x y + ∂bar x y + x ∂y - x ∂bar y`. -/
theorem deligneMul_two_mul_sub_one {p q : ℤ} {x y : A} (hx : x ∈ X.delignePiece p (2 * p - 1))
    (hy : y ∈ X.delignePiece q (2 * q - 1)) :
    X.deligneMul p q (2 * p - 1) (2 * q - 1) x y =
      -(X.del x * y) + X.delBar x * y + x * X.del y - x * X.delBar y := by
  -- In the critical degree the projections of `d x` are `∂ x` and `∂bar x`.
  have key : ∀ {p : ℤ} {x : A}, x ∈ 𝒜 (p - 1, p - 1) →
      supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x) -
        supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x) = X.del x - X.delBar x := by
    intro p x hx
    have hdel := X.del_mem hx
    have hdelBar := X.delBar_mem hx
    rw [sub_add_cancel] at hdel hdelBar
    rw [DolbeaultComplex.d_apply, map_add, map_add, supportedProj_of_mem hdel (by region_omega),
      supportedProj_of_notMem hdelBar (by region_omega),
      supportedProj_of_notMem hdel (by region_omega),
      supportedProj_of_mem hdelBar (by region_omega)]
    abel
  rw [deligneMul_of_lt_of_lt (by omega) (by omega) hx hy,
    key (DolbeaultComplex.mem_delignePiece_two_mul_sub_one_iff.1 hx).1,
    key (DolbeaultComplex.mem_delignePiece_two_mul_sub_one_iff.1 hy).1]
  simp [Int.negOnePow_sub, Int.negOnePow_two_mul, sub_mul, mul_sub]
  abel

/-- Burgos's formula from both critical degrees on: for `x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)` with
`2p ≤ n` and `2q ≤ m`, `x • y = x y`. -/
theorem deligneMul_of_le_of_le {p q n m : ℤ} {x y : A} (hn : 2 * p ≤ n) (hm : 2 * q ≤ m)
    (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n m x y = x * y := by
  rw [DolbeaultComplex.mem_delignePiece_of_le hn] at hx
  rw [DolbeaultComplex.mem_delignePiece_of_le hm] at hy
  rw [deligneMul_apply, DolbeaultComplex.deligneToConeMap_of_le hn,
    DolbeaultComplex.deligneToConeMap_of_le hm, deligneConeMul_apply,
    DolbeaultComplex.coneToDeligneMap_of_le (by omega)]
  simp only [mul_zero, zero_mul, add_zero, smul_zero, map_zero]
  exact supportedProj_eq_self_of_subset (T := {i : ℤ × ℤ | p + q ≤ i.1 ∧ p + q ≤ i.2})
    subset_rfl (mul_mem_iSup (by region_omega) hx.1 hy.1)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [SetLike.GradedMul 𝒜] in
/-- The product `x * (y + y) / 2` occurring in the mixed cases is `x * y`. -/
private theorem inv_two_smul_mul_add_self (x y : A) : (2⁻¹ : ℝ) • (x * (y + y)) = x * y := by
  rw [mul_add, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [SetLike.GradedMul 𝒜] in
/-- Burgos's formula in the mixed case below the critical degree of the product: for
`x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)` with `n < 2p`, `2q ≤ m` and `n + m < 2(p + q)`,
`x • y = π_L (x y)`, where `π_L` projects onto the types `(r, s)` with `r, s < p + q`. -/
theorem deligneMul_of_lt_of_le_of_lt {p q n m : ℤ} {x y : A} (hn : n < 2 * p) (hm : 2 * q ≤ m)
    (hnm : n + m < 2 * (p + q)) (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n m x y = supportedProj 𝒜 {i | i.1 < p + q ∧ i.2 < p + q} (x * y) := by
  rw [DolbeaultComplex.mem_delignePiece_of_lt hn] at hx
  rw [DolbeaultComplex.mem_delignePiece_of_le hm] at hy
  have hxy := X.mul_mem_twist hx.2 hy.2
  rw [show p - 1 + q = p + q - 1 by ring] at hxy
  rw [deligneMul_apply, DolbeaultComplex.deligneToConeMap_of_lt hn,
    DolbeaultComplex.deligneToConeMap_of_le hm, deligneConeMul_apply,
    DolbeaultComplex.coneToDeligneMap_of_lt hnm]
  simp only [mul_zero, smul_zero, add_zero, inv_two_smul_mul_add_self]
  exact X.conj.twistProj_of_mem (X.conj.map_mem_twist X.conj
    (fun z ↦ DolbeaultComplex.conj_supportedProj_low (p + q) z) hxy)

omit [SetLike.GradedMul 𝒜] in
/-- Burgos's formula in the mixed case from the critical degree of the product on: for
`n < 2p`, `2q ≤ m` and `2(p + q) ≤ n + m`,
`x • y = π_PP (ρ(x) y) + 2 π_t π_PP d π_Q (x y)`, where `t = p + q`, `ρ(x) = π_Qbar d x - π_Q d x`
is as in `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_lt`, and `π_PP` and `π_Q` project
onto the types `(r, s)` with `t ≤ r, s` and with `r < t ≤ s`. -/
theorem deligneMul_of_lt_of_le_of_le {p q n m : ℤ} (x y : A) (hn : n < 2 * p) (hm : 2 * q ≤ m)
    (hnm : 2 * (p + q) ≤ n + m) :
    X.deligneMul p q n m x y =
      supportedProj 𝒜 {i | p + q ≤ i.1 ∧ p + q ≤ i.2}
          ((supportedProj 𝒜 {i | p ≤ i.1 ∧ i.2 < p} (X.d x) -
            supportedProj 𝒜 {i | i.1 < p ∧ p ≤ i.2} (X.d x)) * y) +
        2 • X.conj.twistProj (p + q) (supportedProj 𝒜 {i | p + q ≤ i.1 ∧ p + q ≤ i.2}
          (X.d (supportedProj 𝒜 {i | i.1 < p + q ∧ p + q ≤ i.2} (x * y)))) := by
  rw [deligneMul_apply, DolbeaultComplex.deligneToConeMap_of_lt hn,
    DolbeaultComplex.deligneToConeMap_of_le hm, deligneConeMul_apply,
    DolbeaultComplex.coneToDeligneMap_of_le hnm]
  simp only [mul_zero, smul_zero, add_zero, inv_two_smul_mul_add_self]

omit [SetLike.GradedMul 𝒜] in
/-- Burgos's formula in the swapped mixed case below the critical degree of the product: for
`x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)` with `2p ≤ n`, `m < 2q` and `n + m < 2(p + q)`,
`x • y = (-1) ^ n π_L (x y)`, where `π_L` projects onto the types `(r, s)` with `r, s < p + q`.
It follows from `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_le_of_lt` by graded
commutativity. -/
theorem deligneMul_of_le_of_lt_of_lt {p q n m : ℤ} {x y : A} (hn : 2 * p ≤ n) (hm : m < 2 * q)
    (hnm : n + m < 2 * (p + q)) (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n m x y =
      n.negOnePow • supportedProj 𝒜 {i | i.1 < p + q ∧ i.2 < p + q} (x * y) := by
  have hx' : x ∈ DolbeaultComplex.totalPiece 𝒜 n := DolbeaultComplex.mem_totalPiece.2
    (mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = n ∧ p ≤ i.1 ∧ p ≤ i.2})
      (fun _ hi ↦ hi.1) ((DolbeaultComplex.mem_delignePiece_of_le hn).1 hx).1)
  have hy' : y ∈ DolbeaultComplex.totalPiece 𝒜 (m - 1) := DolbeaultComplex.mem_totalPiece.2
    (mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = m - 1 ∧ i.1 < q ∧ i.2 < q})
      (fun _ hi ↦ hi.1) ((DolbeaultComplex.mem_delignePiece_of_lt hm).1 hy).1)
  have hs : (m * n).negOnePow * (n * (m - 1)).negOnePow = n.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨n * m - n, by ring⟩
  rw [deligneMul_comm hy hx, deligneMul_of_lt_of_le_of_lt hm hn (by omega) hy hx, add_comm q p,
    X.mul_comm_of_mem_totalPiece hx' hy', map_zsmul_unit, smul_smul, hs]

omit [SetLike.GradedMul 𝒜] in
/-- Burgos's formula in the swapped mixed case from the critical degree of the product on: for
`x ∈ Dⁿ(A, p)` and `y ∈ Dᵐ(A, q)` with `2p ≤ n`, `m < 2q` and `2(p + q) ≤ n + m`,
`x • y = π_PP (x ρ(y)) + (-1) ^ n 2 π_t π_PP d π_Q (x y)`, where `t = p + q`,
`ρ(y) = π_Qbar d y - π_Q d y` is as in `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_lt`,
and `π_PP` and `π_Q` project onto the types `(r, s)` with `t ≤ r, s` and with `r < t ≤ s`. It
follows from `TauCeti.Hodge.DolbeaultAlgebra.deligneMul_of_lt_of_le_of_le` by graded
commutativity. -/
theorem deligneMul_of_le_of_lt_of_le {p q n m : ℤ} {x y : A} (hn : 2 * p ≤ n) (hm : m < 2 * q)
    (hnm : 2 * (p + q) ≤ n + m) (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n m x y =
      supportedProj 𝒜 {i | p + q ≤ i.1 ∧ p + q ≤ i.2}
          (x * (supportedProj 𝒜 {i | q ≤ i.1 ∧ i.2 < q} (X.d y) -
            supportedProj 𝒜 {i | i.1 < q ∧ q ≤ i.2} (X.d y))) +
        n.negOnePow • 2 • X.conj.twistProj (p + q) (supportedProj 𝒜
          {i | p + q ≤ i.1 ∧ p + q ≤ i.2}
          (X.d (supportedProj 𝒜 {i | i.1 < p + q ∧ p + q ≤ i.2} (x * y)))) := by
  have hx' : x ∈ DolbeaultComplex.totalPiece 𝒜 n := DolbeaultComplex.mem_totalPiece.2
    (mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = n ∧ p ≤ i.1 ∧ p ≤ i.2})
      (fun _ hi ↦ hi.1) ((DolbeaultComplex.mem_delignePiece_of_le hn).1 hx).1)
  have hy' : y ∈ DolbeaultComplex.totalPiece 𝒜 (m - 1) := DolbeaultComplex.mem_totalPiece.2
    (mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = m - 1 ∧ i.1 < q ∧ i.2 < q})
      (fun _ hi ↦ hi.1) ((DolbeaultComplex.mem_delignePiece_of_lt hm).1 hy).1)
  have hdy := DolbeaultComplex.d_mem_totalPiece (X := X.toDolbeaultComplex) hy'
  rw [sub_add_cancel, DolbeaultComplex.mem_totalPiece] at hdy
  have hρ : supportedProj 𝒜 {i | q ≤ i.1 ∧ i.2 < q} (X.d y) -
      supportedProj 𝒜 {i | i.1 < q ∧ q ≤ i.2} (X.d y) ∈ DolbeaultComplex.totalPiece 𝒜 m :=
    DolbeaultComplex.mem_totalPiece.2
      (sub_mem (supportedProj_mem_iSup_of_mem hdy) (supportedProj_mem_iSup_of_mem hdy))
  have hs : (m * n).negOnePow * (n * (m - 1)).negOnePow = n.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨n * m - n, by ring⟩
  have hs' : (m * n).negOnePow * (n * m).negOnePow = 1 := by
    rw [mul_comm m n, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
  rw [deligneMul_comm hy hx, deligneMul_of_lt_of_le_of_le y x hm hn (by omega), add_comm q p,
    X.mul_comm_of_mem_totalPiece hx' hρ, X.mul_comm_of_mem_totalPiece hx' hy']
  simp only [map_zsmul_unit, smul_add, smul_smul, hs, hs', one_smul, smul_comm _ (2 : ℕ)]

end Formulas

/-! ### Units -/

section Unit

variable {e : A}

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [DirectSum.Decomposition 𝒜] in
/-- A multiplicative identity `e` of type `(0, 0)` fixed by the conjugation lies in
`D⁰(A, 0)`. -/
theorem mem_delignePiece_zero_zero (he : e ∈ 𝒜 (0, 0)) (he' : X.conj.toEquiv e = e) :
    e ∈ X.delignePiece 0 0 := by
  rw [DolbeaultComplex.mem_delignePiece_of_le (by norm_num)]
  refine ⟨Submodule.mem_iSup_of_mem ⟨(0, 0), by simp⟩ he, ?_⟩
  rw [Conjugation.mem_twist, Int.negOnePow_zero, one_smul, he']

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The Deligne differential of `D(A, 0)` in degree `0` vanishes on a left multiplicative
identity `e` of type `(0, 0)`. -/
theorem deligneDiff_eq_zero_of_mul_eq (he : e ∈ 𝒜 (0, 0)) (hl : ∀ a, e * a = a) :
    X.deligneDiff 0 0 e = 0 := by
  have hd := X.mul_eq_left_of_mul_eq he hl (DolbeaultComplex.d_mem_totalPiece
    (X := X.toDolbeaultComplex) (DolbeaultComplex.mem_totalPiece_of_mem he))
  have h := X.d_mul he e
  rw [hl, hd, zero_add, Int.negOnePow_zero, one_smul, hl, left_eq_add] at h
  rw [DolbeaultComplex.deligneDiff_of_le (by norm_num), h]

variable [SetLike.GradedMul 𝒜]

/-- A left multiplicative identity `e` of type `(0, 0)` fixed by the conjugation is a right unit
for the product of the Deligne complexes. -/
theorem deligneMul_eq_left_of_mul_eq {q m : ℤ} {y : A} (he : e ∈ 𝒜 (0, 0))
    (he' : X.conj.toEquiv e = e) (hl : ∀ a, e * a = a) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul q 0 m 0 y e = y := by
  have he₀ := X.mem_delignePiece_zero_zero he he'
  rcases lt_or_ge m (2 * q) with hm | hm
  · rw [deligneMul_of_lt_of_le_of_lt hm (by norm_num) (by omega) hy he₀]
    rw [DolbeaultComplex.mem_delignePiece_of_lt hm] at hy
    rw [X.mul_eq_left_of_mul_eq he hl (DolbeaultComplex.mem_totalPiece.2 (mem_iSup_of_subset
        (S := {i : ℤ × ℤ | i.1 + i.2 = m - 1 ∧ i.1 < q ∧ i.2 < q}) (fun _ hi ↦ hi.1) hy.1)),
      add_zero]
    exact supportedProj_eq_self_of_subset
      (S := {i : ℤ × ℤ | i.1 < q ∧ i.2 < q})
      (T := {i : ℤ × ℤ | i.1 + i.2 = m - 1 ∧ i.1 < q ∧ i.2 < q}) (fun _ ↦ by region_omega) hy.1
  · rw [deligneMul_of_le_of_le hm (by norm_num) hy he₀]
    rw [DolbeaultComplex.mem_delignePiece_of_le hm] at hy
    exact X.mul_eq_left_of_mul_eq he hl (DolbeaultComplex.mem_totalPiece.2 (mem_iSup_of_subset
      (S := {i : ℤ × ℤ | i.1 + i.2 = m ∧ q ≤ i.1 ∧ q ≤ i.2}) (fun _ hi ↦ hi.1) hy.1))

/-- A left multiplicative identity `e` of type `(0, 0)` fixed by the conjugation is a left unit
for the product of the Deligne complexes. -/
theorem deligneMul_eq_right_of_mul_eq {q m : ℤ} {y : A} (he : e ∈ 𝒜 (0, 0))
    (he' : X.conj.toEquiv e = e) (hl : ∀ a, e * a = a) (hy : y ∈ X.delignePiece q m) :
    X.deligneMul 0 q 0 m e y = y := by
  rw [deligneMul_comm hy (X.mem_delignePiece_zero_zero he he'), mul_zero, Int.negOnePow_zero,
    one_smul, X.deligneMul_eq_left_of_mul_eq he he' hl hy]

end Unit

end Deligne

end DolbeaultAlgebra

/-- A morphism of real Dolbeault complexes between real Dolbeault algebras which is
multiplicative commutes with the products of the Deligne complexes. -/
theorem DolbeaultComplex.Hom.map_deligneMul {𝒜 : ℤ × ℤ → Submodule ℂ A}
    [DirectSum.Decomposition 𝒜] {X : DolbeaultAlgebra 𝒜} {B : Type u} [NonUnitalRing B]
    [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] {ℬ : ℤ × ℤ → Submodule ℂ B}
    [DirectSum.Decomposition ℬ] {Y : DolbeaultAlgebra ℬ}
    (f : DolbeaultComplex.Hom X.toDolbeaultComplex Y.toDolbeaultComplex)
    (hf : ∀ a b, f (a * b) = f a * f b) (p q n m : ℤ) (x y : A) :
    f (X.deligneMul p q n m x y) = Y.deligneMul p q n m (f x) (f y) := by
  rw [DolbeaultAlgebra.deligneMul_apply, DolbeaultAlgebra.deligneMul_apply,
    f.map_coneToDeligneMap, ← f.map_deligneToConeMap, ← f.map_deligneToConeMap]
  have hs : ∀ (c : ℝ) z, f (c • z) = c • f z := fun c z ↦ by
    rw [← f.coe_toLinearMap, LinearMap.map_smul_of_tower]
  simp only [deligneConeMul_apply, hs, hf, map_add, map_zsmul_unit]

end TauCeti.Hodge
