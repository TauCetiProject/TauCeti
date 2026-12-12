/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Product

/-!
# Associativity of the product on the Deligne complexes up to homotopy

Burgos's product `x • y` on the Deligne complexes `D(A, p)` of a real Dolbeault algebra `A`
(`TauCeti.Hodge.DolbeaultAlgebra.deligneMul`) is graded commutative and satisfies the Leibniz rule,
but it is not associative on the nose. This file constructs an explicit trilinear homotopy `h` of
degree `-1` between its two bracketings: for `x ∈ Dⁿ(A, p)`, `y ∈ Dᵐ(A, q)` and `z ∈ Dᵏ(A, r)`,

`d_D h(x, y, z) + h(d_D x, y, z) + (-1) ^ n h(x, d_D y, z) + (-1) ^ (n + m) h(x, y, d_D z) =`
`(x • y) • z - x • (y • z)`,

where the left side is the differential of `h` for the Koszul sign convention on the triple
tensor product. Thus the product becomes associative on the cohomology of the Deligne complexes,
which for the logarithmic Dolbeault algebra of a smooth complex variety is real
Deligne–Beilinson cohomology. The homotopy is natural for multiplicative morphisms and vanishes
on triples of vectors lying at or above their critical degrees `2p`, `2q` and `2r`, where the
product is the product of `A`.

The construction has two steps.

* On the Deligne cones, the product `∪` (`TauCeti.Hodge.deligneConeMul`), the average of
  Beilinson's products `∪₀` and `∪₁`, is not associative either. For `a = (r, f, ω)`,
  `b = (r', f', ω')` and `c = (r'', f'', ω'')` of degrees `n`, `m` and `k`, the first two
  coordinates of `(a ∪ b) ∪ c - a ∪ (b ∪ c)` vanish and its third is
  `(-ω (r' - f') (r'' - f'') + (-1) ^ (n + m) (r - f) (r' - f') ω'') / 4`.
  Since the third coordinate of the cone differential is `f - r - d ω`, this associator is
  `D H + H D` for the trilinear map `H(a, b, c) = (0, 0, (-1) ^ (n + m) ω (r' - f') ω'' / 4)`
  of degree `-1` (`TauCeti.Hodge.deligneConeMulAssocHomotopy`).
* The product of the Deligne complexes is `x • y = π(i x ∪ i y)`, where `i` and `π` are the
  inclusion of `D(A, p)` into the cone and the projection back, and `i π = 1 + d s + s d` for the
  contraction `s` of the cone. Expanding `i π` in both bracketings and moving the differentials
  across `∪` by the Leibniz rule shows that
  `h(x, y, z) = π(H(i x, i y, i z) + s(i x ∪ i y) ∪ i z - (-1) ^ n i x ∪ s(i y ∪ i z))`
  is a homotopy between them (`TauCeti.Hodge.DolbeaultAlgebra.deligneMulAssocHomotopy`).

As for the product, the homotopies are restrictions of real-trilinear maps on the ambient spaces.

## Main definitions

* `TauCeti.Hodge.deligneConeMulAssocHomotopy`: the homotopy between the two bracketings of the
  product of the Deligne cones, on the ambient spaces.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneMulAssocHomotopy`: the homotopy between the two
  bracketings of the product of the Deligne complexes, on the ambient spaces.

## Main results

* `TauCeti.Hodge.DolbeaultAlgebra.deligneConeDiff_deligneConeMulAssocHomotopy_add`: the homotopy
  identity on the Deligne cones.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneMulAssocHomotopy_mem`: the homotopy carries
  `Dⁿ(A, p) × Dᵐ(A, q) × Dᵏ(A, r)` into `D^{n+m+k-1}(A, p + q + r)`.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneDiff_deligneMulAssocHomotopy_add`: the homotopy identity
  `d_D h + h d = (x • y) • z - x • (y • z)` on the Deligne complexes.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneMulAssocHomotopy_eq_zero_of_le`: the homotopy vanishes
  from the critical degrees on.
* `TauCeti.Hodge.DolbeaultComplex.Hom.map_deligneMulAssocHomotopy`: the homotopy is natural for
  multiplicative morphisms.

## References

* A. A. Beilinson, *Higher regulators and values of L-functions*, J. Soviet Math. 30 (1985),
  for the products `∪₀` and `∪₁` on the cones.
* J. I. Burgos Gil, *Arithmetic Chow rings and Deligne–Beilinson cohomology*, J. Algebraic Geom.
  6 (1997), 335–377.
* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Proposition 5.15.
-/

public section

namespace TauCeti.Hodge

universe u

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The homotopy between the two bracketings of the product of the Deligne cones, on the ambient
spaces: for `x = (r, f, ω)` of degree `n`, `y = (r', f', ω')` of degree `m` and
`z = (r'', f'', ω'')`, `H(x, y, z) = (0, 0, (-1) ^ (n + m) ω (r' - f') ω'' / 4)`. It is
real-trilinear; the homotopy identity is
`TauCeti.Hodge.DolbeaultAlgebra.deligneConeDiff_deligneConeMulAssocHomotopy_add`. -/
noncomputable def deligneConeMulAssocHomotopy (n m : ℤ) :
    A × A × A →ₗ[ℝ] A × A × A →ₗ[ℝ] A × A × A →ₗ[ℝ] A × A × A :=
  (n + m).negOnePow • (4⁻¹ : ℝ) • ((LinearMap.mul ℝ A).compl₁₂
    (LinearMap.snd ℝ A A ∘ₗ LinearMap.snd ℝ A (A × A))
    (LinearMap.fst ℝ A (A × A) - LinearMap.fst ℝ A A ∘ₗ LinearMap.snd ℝ A (A × A))).compr₂
    (((LinearMap.mul ℝ A).compr₂ (LinearMap.inr ℝ A (A × A) ∘ₗ LinearMap.inr ℝ A A)).compl₂
      (LinearMap.snd ℝ A A ∘ₗ LinearMap.snd ℝ A (A × A)))

/-- The homotopy between the two bracketings of the product of the Deligne cones is
`H((r, f, ω), (r', f', ω'), (r'', f'', ω'')) = (0, 0, (-1) ^ (n + m) ω (r' - f') ω'' / 4)`. -/
@[simp]
theorem deligneConeMulAssocHomotopy_apply (n m : ℤ) (x y z : A × A × A) :
    deligneConeMulAssocHomotopy n m x y z =
      (0, 0, (4⁻¹ : ℝ) • (n + m).negOnePow • (x.2.2 * (y.1 - y.2.1) * z.2.2)) := by
  simp [deligneConeMulAssocHomotopy, Prod.smul_mk, smul_comm ((n + m).negOnePow) (4⁻¹ : ℝ)]

namespace DolbeaultAlgebra

variable {𝒜 : ℤ × ℤ → Submodule ℂ A}

/-! ### The homotopy on the Deligne cones -/

section Cone

variable {X : DolbeaultAlgebra 𝒜}

/-- The homotopy identity on the Deligne cones: for `x` of degree `n` and `y` of degree `m`,
`D H(x, y, z) + H(D x, y, z) + (-1) ^ n H(x, D y, z) + (-1) ^ (n + m) H(x, y, D z)` is
`(x ∪ y) ∪ z - x ∪ (y ∪ z)`. -/
theorem deligneConeDiff_deligneConeMulAssocHomotopy_add {p q n m : ℤ} {x y : A × A × A}
    (hx : x ∈ X.deligneConePiece p n) (hy : y ∈ X.deligneConePiece q m) (z : A × A × A) :
    X.deligneConeDiff (deligneConeMulAssocHomotopy n m x y z) +
        (deligneConeMulAssocHomotopy (n + 1) m (X.deligneConeDiff x) y z +
          n.negOnePow • deligneConeMulAssocHomotopy n (m + 1) x (X.deligneConeDiff y) z +
          (n + m).negOnePow • deligneConeMulAssocHomotopy n m x y (X.deligneConeDiff z)) =
      deligneConeMul (n + m) (deligneConeMul n x y) z -
        deligneConeMul n x (deligneConeMul m y z) := by
  obtain ⟨-, -, hω⟩ := DolbeaultComplex.mem_deligneConePiece.1 hx
  obtain ⟨hr', hf', -⟩ := DolbeaultComplex.mem_deligneConePiece.1 hy
  have hρ : y.1 - y.2.1 ∈ DolbeaultComplex.totalPiece 𝒜 m :=
    sub_mem (DolbeaultComplex.mem_twistPiece.1 hr').1
      (DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece q m hf')
  have h₁ := X.d_mul_of_mem_totalPiece hρ z.2.2
  have h₂ := X.d_mul_of_mem_totalPiece hω ((y.1 - y.2.1) * z.2.2)
  rw [Int.negOnePow_sub, Int.negOnePow_one] at h₂
  simp only [deligneConeMulAssocHomotopy_apply, DolbeaultComplex.deligneConeDiff_apply,
    deligneConeMul_apply, map_zero, zero_sub, Prod.mk_add_mk, Prod.smul_mk,
    smul_zero, add_zero, Prod.mk_sub_mk, mul_assoc, sub_self, Prod.mk.injEq, true_and]
  rw [LinearMap.map_smul_of_tower, map_zsmul_unit, h₂, h₁, map_sub]
  simp only [Int.negOnePow_add, Int.negOnePow_one]
  rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    rcases Int.units_eq_one_or m.negOnePow with h' | h' <;>
    simp only [h, h', one_smul, Units.neg_smul, neg_neg, smul_add, smul_neg, smul_sub, mul_one,
      mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc,
      mul_smul_comm] <;> module

/-- The homotopy of the Deligne cones carries `Kⁿ(p) × Kᵐ(q) × Kᵏ(r)` into
`K^{n+m+k-1}(p + q + r)`. -/
theorem deligneConeMulAssocHomotopy_mem [SetLike.GradedMul 𝒜] {p q r n m k : ℤ}
    {x y z : A × A × A} (hx : x ∈ X.deligneConePiece p n) (hy : y ∈ X.deligneConePiece q m)
    (hz : z ∈ X.deligneConePiece r k) :
    deligneConeMulAssocHomotopy n m x y z ∈ X.deligneConePiece (p + q + r) (n + m + k - 1) := by
  obtain ⟨-, -, hω⟩ := DolbeaultComplex.mem_deligneConePiece.1 hx
  obtain ⟨hr', hf', -⟩ := DolbeaultComplex.mem_deligneConePiece.1 hy
  obtain ⟨-, -, hω''⟩ := DolbeaultComplex.mem_deligneConePiece.1 hz
  have hρ : y.1 - y.2.1 ∈ DolbeaultComplex.totalPiece 𝒜 m :=
    sub_mem (DolbeaultComplex.mem_twistPiece.1 hr').1
      (DolbeaultComplex.hodgeFiltrationPiece_le_totalPiece q m hf')
  have h := DolbeaultComplex.mul_mem_totalPiece (DolbeaultComplex.mul_mem_totalPiece hω hρ) hω''
  rw [show n - 1 + m + (k - 1) = n + m + k - 1 - 1 by ring] at h
  rw [deligneConeMulAssocHomotopy_apply]
  exact DolbeaultComplex.mem_deligneConePiece.2 ⟨zero_mem _, zero_mem _,
    Submodule.smul_mem _ _ (Submodule.smul_of_tower_mem _ _ h)⟩

end Cone

/-! ### The homotopy on the Deligne complexes -/

section Deligne

variable [DirectSum.Decomposition 𝒜] (X : DolbeaultAlgebra 𝒜)

/-- The homotopy between the two bracketings of Burgos's product of the Deligne complexes of a
real Dolbeault algebra, on the ambient space: for `x`, `y` and `z` of degrees `n`, `m` and `k`
in the Deligne complexes of twists `p`, `q` and `r`,
`h(x, y, z) = π(H(i x, i y, i z) + s(i x ∪ i y) ∪ i z - (-1) ^ n i x ∪ s(i y ∪ i z))`, where `i`
and `π` are the inclusions into the Deligne cones and the projections back, `s` the contractions
of the cones, `∪` their product and `H` its homotopy
`TauCeti.Hodge.deligneConeMulAssocHomotopy`. The homotopy identity is
`TauCeti.Hodge.DolbeaultAlgebra.deligneDiff_deligneMulAssocHomotopy_add`. -/
noncomputable def deligneMulAssocHomotopy (p q r n m k : ℤ) : A →ₗ[ℝ] A →ₗ[ℝ] A →ₗ[ℝ] A :=
  LinearMap.compr₂
    (((deligneConeMulAssocHomotopy n m).compl₁₂ ((X.deligneToConeMap p n).restrictScalars ℝ)
        ((X.deligneToConeMap q m).restrictScalars ℝ)).compr₂
          (LinearMap.lcomp ℝ (A × A × A) ((X.deligneToConeMap r k).restrictScalars ℝ)) +
      (((deligneConeMul n).compl₁₂ ((X.deligneToConeMap p n).restrictScalars ℝ)
        ((X.deligneToConeMap q m).restrictScalars ℝ)).compr₂
          (X.deligneConeContraction (p + q))).compr₂
            ((deligneConeMul (n + m - 1)).compl₂ ((X.deligneToConeMap r k).restrictScalars ℝ)) +
      -- The sign `-(-1) ^ n` is written `(-1) ^ (n + 1)`: instance search does not find the
      -- subtraction of these trilinear maps.
      (n + 1).negOnePow • ((LinearMap.llcomp ℝ A (A × A × A) (A × A × A)).compl₁₂
        (deligneConeMul n ∘ₗ (X.deligneToConeMap p n).restrictScalars ℝ)
        (((deligneConeMul m).compl₁₂ ((X.deligneToConeMap q m).restrictScalars ℝ)
          ((X.deligneToConeMap r k).restrictScalars ℝ)).compr₂
            (X.deligneConeContraction (q + r))) : A →ₗ[ℝ] A →ₗ[ℝ] A →ₗ[ℝ] A × A × A))
    (LinearMap.llcomp ℝ A (A × A × A) A (X.coneToDeligneMap (p + q + r) (n + m + k - 1)))

/-- The homotopy of the Deligne complexes is
`h(x, y, z) = π(H(i x, i y, i z) + s(i x ∪ i y) ∪ i z - (-1) ^ n i x ∪ s(i y ∪ i z))`. -/
theorem deligneMulAssocHomotopy_apply (p q r n m k : ℤ) (x y z : A) :
    X.deligneMulAssocHomotopy p q r n m k x y z =
      X.coneToDeligneMap (p + q + r) (n + m + k - 1)
        (deligneConeMulAssocHomotopy n m (X.deligneToConeMap p n x) (X.deligneToConeMap q m y)
            (X.deligneToConeMap r k z) +
          deligneConeMul (n + m - 1) (X.deligneConeContraction (p + q)
            (deligneConeMul n (X.deligneToConeMap p n x) (X.deligneToConeMap q m y)))
            (X.deligneToConeMap r k z) -
          n.negOnePow • deligneConeMul n (X.deligneToConeMap p n x)
            (X.deligneConeContraction (q + r)
              (deligneConeMul m (X.deligneToConeMap q m y) (X.deligneToConeMap r k z)))) := by
  simp only [deligneMulAssocHomotopy, LinearMap.compr₂_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.lcomp_apply,
    LinearMap.llcomp_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_restrictScalars]
  rw [Int.negOnePow_succ, Units.neg_smul, ← sub_eq_add_neg]

/-- The vector of the cone `s(x ∪ y) ∪ z - (-1) ^ n x ∪ s(y ∪ z) + H(x, y, z)` whose projection
is the homotopy of the Deligne complexes, for `x`, `y` and `z` in the cones. -/
private noncomputable def coneAssocHomotopy (p q r n m : ℤ) (x y z : A × A × A) : A × A × A :=
  deligneConeMulAssocHomotopy n m x y z +
    deligneConeMul (n + m - 1) (X.deligneConeContraction (p + q) (deligneConeMul n x y)) z -
    n.negOnePow • deligneConeMul n x (X.deligneConeContraction (q + r) (deligneConeMul m y z))

variable {X}

private theorem deligneMulAssocHomotopy_eq (p q r n m k : ℤ) (x y z : A) :
    X.deligneMulAssocHomotopy p q r n m k x y z =
      X.coneToDeligneMap (p + q + r) (n + m + k - 1) (coneAssocHomotopy X p q r n m
        (X.deligneToConeMap p n x) (X.deligneToConeMap q m y) (X.deligneToConeMap r k z)) :=
  deligneMulAssocHomotopy_apply X p q r n m k x y z

/-- The homotopy of the Deligne complexes vanishes on vectors at or above their critical degrees,
where the product is the product of `A` and is associative. -/
theorem deligneMulAssocHomotopy_eq_zero_of_le {p q r n m k : ℤ} (hn : 2 * p ≤ n)
    (hm : 2 * q ≤ m) (hk : 2 * r ≤ k) (x y z : A) :
    X.deligneMulAssocHomotopy p q r n m k x y z = 0 := by
  simp [deligneMulAssocHomotopy_apply, DolbeaultComplex.deligneToConeMap_of_le hn,
    DolbeaultComplex.deligneToConeMap_of_le hm, DolbeaultComplex.deligneToConeMap_of_le hk,
    DolbeaultComplex.deligneConeContraction_apply]

variable [SetLike.GradedMul 𝒜]

private theorem coneAssocHomotopy_mem {p q r n m k : ℤ} {x y z : A × A × A}
    (hx : x ∈ X.deligneConePiece p n) (hy : y ∈ X.deligneConePiece q m)
    (hz : z ∈ X.deligneConePiece r k) :
    coneAssocHomotopy X p q r n m x y z ∈ X.deligneConePiece (p + q + r) (n + m + k - 1) := by
  have hu := deligneConeMul_mem hx hy
  have hv := deligneConeMul_mem hy hz
  rw [← sub_add_cancel (n + m) 1] at hu
  rw [← sub_add_cancel (m + k) 1] at hv
  have h₁ := deligneConeMul_mem (DolbeaultComplex.deligneConeContraction_mem hu) hz
  have h₂ := deligneConeMul_mem hx (DolbeaultComplex.deligneConeContraction_mem hv)
  rw [show n + m - 1 + k = n + m + k - 1 by ring] at h₁
  rw [show p + (q + r) = p + q + r by ring, show n + (m + k - 1) = n + m + k - 1 by ring] at h₂
  exact sub_mem (add_mem (deligneConeMulAssocHomotopy_mem hx hy hz) h₁)
    (Submodule.smul_of_tower_mem _ _ h₂)

/-- The homotopy identity on the cones behind the one on the Deligne complexes: the vectors
`coneAssocHomotopy` form a homotopy between the two bracketings of the product
`(x, y) ↦ i π (x ∪ y)` transferred to the cones. -/
private theorem coneAssocHomotopy_spec {p q r n m k : ℤ} {x y z : A × A × A}
    (hx : x ∈ X.deligneConePiece p n) (hy : y ∈ X.deligneConePiece q m)
    (hz : z ∈ X.deligneConePiece r k) :
    X.deligneConeDiff (coneAssocHomotopy X p q r n m x y z) +
        (coneAssocHomotopy X p q r (n + 1) m (X.deligneConeDiff x) y z +
          n.negOnePow • coneAssocHomotopy X p q r n (m + 1) x (X.deligneConeDiff y) z +
          (n + m).negOnePow • coneAssocHomotopy X p q r n m x y (X.deligneConeDiff z)) =
      deligneConeMul (n + m) (X.deligneToConeMap (p + q) (n + m)
          (X.coneToDeligneMap (p + q) (n + m) (deligneConeMul n x y))) z -
        deligneConeMul n x (X.deligneToConeMap (q + r) (m + k)
          (X.coneToDeligneMap (q + r) (m + k) (deligneConeMul m y z))) := by
  have hu := deligneConeMul_mem hx hy
  have hv := deligneConeMul_mem hy hz
  -- Replace `i π` by `1 + d s + s d`, then move `d` across the products by the Leibniz rule.
  rw [DolbeaultComplex.deligneToConeMap_coneToDeligneMap hu,
    DolbeaultComplex.deligneToConeMap_coneToDeligneMap hv]
  rw [← sub_add_cancel (n + m) 1] at hu
  have e₁ := deligneConeDiff_deligneConeMul (DolbeaultComplex.deligneConeContraction_mem hu) z
  have e₂ := deligneConeDiff_deligneConeMul hx
    (X.deligneConeContraction (q + r) (deligneConeMul m y z))
  have e₃ := deligneConeDiff_deligneConeMul hx y
  have e₄ := deligneConeDiff_deligneConeMul hy z
  have e₅ := eq_sub_of_add_eq (deligneConeDiff_deligneConeMulAssocHomotopy_add hx hy z)
  rw [sub_add_cancel, Int.negOnePow_sub, Int.negOnePow_one] at e₁
  simp only [coneAssocHomotopy, map_add, map_sub, map_zsmul_unit, LinearMap.add_apply,
    LinearMap.smul_apply, e₁, e₂, e₃, e₄, e₅, show n + 1 + m - 1 = n + m by ring,
    show n + (m + 1) - 1 = n + m by ring, Int.negOnePow_add, Int.negOnePow_one]
  rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    rcases Int.units_eq_one_or m.negOnePow with h' | h' <;>
    simp only [h, h', one_smul, Units.neg_smul, neg_neg, smul_add, smul_neg, smul_sub, mul_one,
      mul_neg] <;> abel

/-- The homotopy of the Deligne complexes carries `Dⁿ(A, p) × Dᵐ(A, q) × Dᵏ(A, r)` into
`D^{n+m+k-1}(A, p + q + r)`. -/
theorem deligneMulAssocHomotopy_mem {p q r n m k : ℤ} {x y z : A}
    (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) (hz : z ∈ X.delignePiece r k) :
    X.deligneMulAssocHomotopy p q r n m k x y z ∈
      X.delignePiece (p + q + r) (n + m + k - 1) := by
  rw [deligneMulAssocHomotopy_eq]
  exact DolbeaultComplex.coneToDeligneMap_mem (coneAssocHomotopy_mem
    (DolbeaultComplex.deligneToConeMap_mem hx) (DolbeaultComplex.deligneToConeMap_mem hy)
    (DolbeaultComplex.deligneToConeMap_mem hz))

/-- Associativity of the product of the Deligne complexes up to homotopy: for `x ∈ Dⁿ(A, p)`,
`y ∈ Dᵐ(A, q)` and `z ∈ Dᵏ(A, r)`,
`d_D h(x, y, z) + h(d_D x, y, z) + (-1) ^ n h(x, d_D y, z) + (-1) ^ (n + m) h(x, y, d_D z)` is
`(x • y) • z - x • (y • z)`. -/
theorem deligneDiff_deligneMulAssocHomotopy_add {p q r n m k : ℤ} {x y z : A}
    (hx : x ∈ X.delignePiece p n) (hy : y ∈ X.delignePiece q m) (hz : z ∈ X.delignePiece r k) :
    X.deligneDiff (p + q + r) (n + m + k - 1) (X.deligneMulAssocHomotopy p q r n m k x y z) +
        (X.deligneMulAssocHomotopy p q r (n + 1) m k (X.deligneDiff p n x) y z +
          n.negOnePow • X.deligneMulAssocHomotopy p q r n (m + 1) k x (X.deligneDiff q m y) z +
          (n + m).negOnePow •
            X.deligneMulAssocHomotopy p q r n m (k + 1) x y (X.deligneDiff r k z)) =
      X.deligneMul (p + q) r (n + m) k (X.deligneMul p q n m x y) z -
        X.deligneMul p (q + r) n (m + k) x (X.deligneMul q r m k y z) := by
  have hx' := DolbeaultComplex.deligneToConeMap_mem hx
  have hy' := DolbeaultComplex.deligneToConeMap_mem hy
  have hz' := DolbeaultComplex.deligneToConeMap_mem hz
  -- Project the homotopy identity on the cones to the Deligne complex.
  have key := congrArg (X.coneToDeligneMap (p + q + r) (n + m + k))
    (coneAssocHomotopy_spec hx' hy' hz')
  rw [DolbeaultComplex.deligneConeDiff_deligneToConeMap hx,
    DolbeaultComplex.deligneConeDiff_deligneToConeMap hy,
    DolbeaultComplex.deligneConeDiff_deligneToConeMap hz, map_add, map_add, map_add,
    map_zsmul_unit, map_zsmul_unit, map_sub,
    ← sub_add_cancel (n + m + k) 1, DolbeaultComplex.coneToDeligneMap_deligneConeDiff
      (coneAssocHomotopy_mem hx' hy' hz'), sub_add_cancel] at key
  rw [deligneMulAssocHomotopy_eq, deligneMulAssocHomotopy_eq, deligneMulAssocHomotopy_eq,
    deligneMulAssocHomotopy_eq, deligneMul_apply, deligneMul_apply, deligneMul_apply,
    deligneMul_apply, show p + (q + r) = p + q + r by ring, show n + (m + k) = n + m + k by ring,
    show n + 1 + m + k - 1 = n + m + k by ring, show n + (m + 1) + k - 1 = n + m + k by ring,
    show n + m + (k + 1) - 1 = n + m + k by ring]
  exact key

end Deligne

end DolbeaultAlgebra

/-- A morphism of real Dolbeault complexes between real Dolbeault algebras which is
multiplicative commutes with the homotopies between the two bracketings of the products of the
Deligne complexes. -/
theorem DolbeaultComplex.Hom.map_deligneMulAssocHomotopy {𝒜 : ℤ × ℤ → Submodule ℂ A}
    [DirectSum.Decomposition 𝒜] {X : DolbeaultAlgebra 𝒜} {B : Type u} [NonUnitalRing B]
    [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] {ℬ : ℤ × ℤ → Submodule ℂ B}
    [DirectSum.Decomposition ℬ] {Y : DolbeaultAlgebra ℬ}
    (f : DolbeaultComplex.Hom X.toDolbeaultComplex Y.toDolbeaultComplex)
    (hf : ∀ a b, f (a * b) = f a * f b) (p q r n m k : ℤ) (x y z : A) :
    f (X.deligneMulAssocHomotopy p q r n m k x y z) =
      Y.deligneMulAssocHomotopy p q r n m k (f x) (f y) (f z) := by
  rw [DolbeaultAlgebra.deligneMulAssocHomotopy_apply,
    DolbeaultAlgebra.deligneMulAssocHomotopy_apply, f.map_coneToDeligneMap,
    ← f.map_deligneToConeMap, ← f.map_deligneToConeMap, ← f.map_deligneToConeMap]
  have hs : ∀ (c : ℝ) w, f (c • w) = c • f w := fun c w ↦ by
    rw [← f.coe_toLinearMap, LinearMap.map_smul_of_tower]
  have h₁ := fun p w ↦ congrArg Prod.fst (f.map_deligneConeContraction p w)
  have h₂ := fun p w ↦ congrArg (Prod.fst ∘ Prod.snd) (f.map_deligneConeContraction p w)
  have h₃ := fun p w ↦ congrArg (Prod.snd ∘ Prod.snd) (f.map_deligneConeContraction p w)
  dsimp only [Function.comp_apply] at h₁ h₂ h₃
  congr 1
  simp only [deligneConeMulAssocHomotopy_apply, deligneConeMul_apply, map_add, map_sub,
    map_zsmul_unit, map_zero, hs, hf, h₁, h₂, h₃, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk]

end TauCeti.Hodge
