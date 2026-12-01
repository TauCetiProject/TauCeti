/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.RingTheory.AlgebraTower
public import TauCeti.Algebra.Star.Basic
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.LinearAlgebra.Complex.Determinant
public import TauCeti.LinearAlgebra.Complex.Finrank
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# The canonical real orientation of a complex vector space

A complex basis `b` of a complex vector space `E` determines the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` of `E` (`Module.Basis.complexToReal`). The real change-of-basis
determinant between two such real bases is the squared modulus of the complex one
(`Module.Basis.det_complexToReal`), so it is positive and all complex bases induce the same real
orientation. A finite-dimensional complex vector space therefore carries a canonical real
orientation `TauCeti.complexOrientation E`, which involves no choice of basis. Complex-linear
equivalences transport it, so complex-linear automorphisms preserve it. On `ℂ` itself it is
Mathlib's standard orientation `Complex.orientation`.

The canonical orientation of a product `E × F` is the ordered product `Orientation.prod` of the
canonical orientations of the factors, the first factor's directions before the second's: the
real basis underlying the complex product basis `(b, c)` is the real basis of `b` followed by that
of `c`. Exchanging two factors of real dimensions `m` and `n` multiplies a product orientation by
`(-1) ^ (m * n)`; for complex factors both real dimensions are even, so the exchange carries the
product of the canonical orientations of `E` and `F` to that of `F` and `E`. More generally, a
complex-linear equivalence `E × F ≃ G × H` carries the product of the canonical orientations of `E`
and `F` to that of `G` and `H`.

This is the linear model for the canonical orientation of a complex manifold, whose chart
transitions have complex-linear derivatives.

A conjugate-linear equivalence `f : E → F`, such as the quaternionic structure `j` of a
two-dimensional complex space or charge conjugation on the kernel and cokernel of a complex-linear
Dirac operator, is real-linear (`LinearEquiv.restrictScalarsₛₗ`). It does not preserve canonical
orientations: in the real basis `(b₀, I • b₀, …)` it sends `I • bᵢ` to `-(I • f bᵢ)`, so it
multiplies the canonical orientation by `(-1) ^ n`, where `n` is the complex dimension. In
particular the real determinant of a conjugate-linear automorphism has the sign of `(-1) ^ n`.
Applied separately to the kernel and to the cokernel of a complex-linear map, the two signs
multiply to `(-1) ^ ind`, where `ind` is its complex index. This is the contribution of the
complex Dirac factor to the sign of charge conjugation on Seiberg–Witten determinant lines, as in
[Taubes, *SW ⇒ Gr*] and [Morgan, *The Seiberg–Witten equations*]; the linear algebra itself is
standard.

The real module structure of `E` is an ambient one compatible with the complex structure
(`IsScalarTower ℝ ℂ E`), as for a complex normed space or a real space with a complex structure.

## Main definitions

* `Module.Basis.complexToReal`: the real basis `(b i, I • b i)` underlying a complex basis `b`.
* `TauCeti.complexOrientation`: the canonical real orientation of a complex vector space, indexed
  by `Fin (2 * finrank ℂ E)`.
* `TauCeti.complexToRealFamily v`: the real family `(v₀, I • v₀, v₁, I • v₁, …)` underlying a
  family `v` of vectors of a complex vector space, which for a complex basis is its real basis.

## Main results

* `Module.Basis.det_complexToReal`: the real determinant between the real bases underlying two
  complex bases is the squared modulus of their complex determinant.
* `Module.Basis.orientation_complexToReal_eq`: all complex bases give the same real orientation.
* `Module.Basis.complexOrientation_eq`: every complex basis computes the canonical orientation.
* `LinearEquiv.map_complexOrientation`: complex-linear equivalences transport canonical
  orientations.
* `LinearEquiv.map_restrictScalarsₛₗ_complexOrientation`: conjugate-linear equivalences multiply
  canonical orientations by `(-1) ^ n`, `n` the complex dimension.
* `LinearEquiv.neg_one_pow_mul_det_restrictScalarsₛₗ_pos`: the real determinant of a
  conjugate-linear automorphism has the sign of `(-1) ^ n`.
* `TauCeti.reindex_complexOrientation_complex`: on `ℂ`, the canonical orientation is
  `Complex.orientation`.
* `TauCeti.prod_complexOrientation`: the product of the canonical orientations of `E` and `F` is
  the canonical orientation of `E × F`.
* `TauCeti.map_prodComm_prod_complexOrientation`: exchanging the factors carries the product of
  canonical orientations of `E` and `F` to that of `F` and `E`, with sign `1`.
* `LinearEquiv.map_prod_complexOrientation`, `LinearEquiv.map_prod_prod_complexOrientation`:
  complex-linear equivalences of products carry products of canonical orientations to products of
  canonical orientations.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, §1.
* D. Huybrechts, *Complex Geometry: An Introduction*, §1.2.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996) (charge conjugation).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
-/

public section

open Module

namespace Module.Basis

variable {ι ι' E F : Type*}
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- The real basis underlying a complex basis `b`: its vectors are `b i` at index `(i, 0)` and
`I • b i` at index `(i, 1)`. -/
noncomputable def complexToReal (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  Complex.basisOneI.smulTower' b

/-- The vectors of the real basis `b.complexToReal` are `Complex.basisOneI k • b i`, that is,
`b i` and `I • b i`. -/
@[simp]
theorem complexToReal_apply (b : Basis ι ℂ E) (i : ι) (k : Fin 2) :
    b.complexToReal (i, k) = Complex.basisOneI k • b i :=
  smulTower'_apply _ _ _

/-- The real coordinates of a vector in the basis `b.complexToReal` are the real and imaginary
parts of its complex coordinates in `b`. -/
@[simp]
theorem complexToReal_repr_apply (b : Basis ι ℂ E) (x : E) (i : ι) (k : Fin 2) :
    b.complexToReal.repr x (i, k) = Complex.basisOneI.repr (b.repr x i) k :=
  smulTower'_repr _ _ _ _

/-- The real basis underlying a complex basis is natural in complex-linear equivalences. -/
theorem complexToReal_map (b : Basis ι ℂ E) (f : E ≃ₗ[ℂ] F) :
    (b.map f).complexToReal = b.complexToReal.map (f.restrictScalars ℝ) :=
  eq_of_apply_eq fun ⟨i, k⟩ ↦ by simp

/-- Reindexing a complex basis reindexes its underlying real basis. -/
theorem complexToReal_reindex (b : Basis ι ℂ E) (e : ι ≃ ι') :
    (b.reindex e).complexToReal = b.complexToReal.reindex (e.prodCongr (Equiv.refl _)) :=
  eq_of_apply_eq fun ⟨i, k⟩ ↦ by simp

variable [Fintype ι] [DecidableEq ι]

/-- The real determinant between the real bases underlying two complex bases is the squared
modulus of their complex determinant. -/
theorem det_complexToReal (b c : Basis ι ℂ E) :
    b.complexToReal.det c.complexToReal = Complex.normSq (b.det c) := by
  -- `c` is the image of `b` under the complex-linear automorphism `f` with `f (b i) = c i`.
  set f : E ≃ₗ[ℂ] E := b.equiv c (Equiv.refl ι)
  have hc : c = b.map f := by simp [f, map_equiv]
  have hcR : ⇑c.complexToReal = (f.restrictScalars ℝ : E →ₗ[ℝ] E) ∘ b.complexToReal := by
    rw [hc, complexToReal_map, coe_map, LinearEquiv.coe_coe]
  have hcC : ⇑c = (f : E →ₗ[ℂ] E) ∘ b := by
    rw [hc, coe_map, LinearEquiv.coe_coe]
  rw [hcR, hcC]
  simp only [det_comp, det_self, mul_one]
  exact LinearMap.det_restrictScalars_eq_normSq _

/-- Any two complex bases induce the same real orientation. -/
theorem orientation_complexToReal_eq (b c : Basis ι ℂ E) :
    b.complexToReal.orientation = c.complexToReal.orientation := by
  rw [orientation_eq_iff_det_pos, det_complexToReal]
  exact Complex.normSq_pos.mpr (b.isUnit_det c).ne_zero

end Module.Basis

namespace TauCeti

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The index equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, k)` to `2 * i + k`. It orders
the real basis `b.complexToReal` as `(b₀, I • b₀, b₁, I • b₁, …)`. -/
def complexRealIndexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- The position of `(i, k)` under `complexRealIndexEquiv` is `2 * i + k`. -/
@[simp]
theorem complexRealIndexEquiv_apply_val (n : ℕ) (i : Fin n) (k : Fin 2) :
    (complexRealIndexEquiv n (i, k) : ℕ) = 2 * i + k := by
  simp [complexRealIndexEquiv, Nat.add_comm]

/-- Under `complexRealIndexEquiv`, `(i, 0)` maps to the even index `2 * i`. -/
@[simp]
theorem complexRealIndexEquiv_zero (n : ℕ) (i : Fin n) :
    complexRealIndexEquiv n (i, 0) = ⟨2 * (i : ℕ), by omega⟩ :=
  Fin.ext (by simp)

/-- Under `complexRealIndexEquiv`, `(i, 1)` maps to the odd index `2 * i + 1`. -/
@[simp]
theorem complexRealIndexEquiv_one (n : ℕ) (i : Fin n) :
    complexRealIndexEquiv n (i, 1) = ⟨2 * (i : ℕ) + 1, by omega⟩ :=
  Fin.ext (by simp)

/-- Under `(complexRealIndexEquiv n).symm`, an even index `2 * i` maps to `(i, 0)`. -/
@[simp]
theorem complexRealIndexEquiv_symm_even (n : ℕ) (i : Fin n) :
    (complexRealIndexEquiv n).symm ⟨2 * (i : ℕ), by omega⟩ = (i, 0) :=
  (Equiv.symm_apply_eq _).2 (complexRealIndexEquiv_zero n i).symm

/-- Under `(complexRealIndexEquiv n).symm`, an odd index `2 * i + 1` maps to `(i, 1)`. -/
@[simp]
theorem complexRealIndexEquiv_symm_odd (n : ℕ) (i : Fin n) :
    (complexRealIndexEquiv n).symm ⟨2 * (i : ℕ) + 1, by omega⟩ = (i, 1) :=
  (Equiv.symm_apply_eq _).2 (complexRealIndexEquiv_one n i).symm

/-- Casting along an equality of real dimensions commutes with `complexRealIndexEquiv`. -/
@[simp]
theorem cast_complexRealIndexEquiv {m n : ℕ} (h : 2 * m = 2 * n) (i : Fin m) (k : Fin 2) :
    Fin.cast h (complexRealIndexEquiv m (i, k)) =
      complexRealIndexEquiv n (Fin.cast (by omega) i, k) :=
  Fin.ext (by simp)

/-- The canonical real orientation of a finite-dimensional complex vector space `E`: the
orientation of the real basis `(b₀, I • b₀, b₁, I • b₁, …)` for any complex basis `b` of `E`
(`Module.Basis.complexOrientation_eq`). -/
noncomputable def complexOrientation : Orientation ℝ E (Fin (2 * finrank ℂ E)) :=
  Orientation.reindex ℝ E (complexRealIndexEquiv _) (finBasis ℂ E).complexToReal.orientation

end TauCeti

namespace Module.Basis

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The canonical real orientation is the orientation of the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` underlying any complex basis `b`. -/
theorem complexOrientation_eq (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    TauCeti.complexOrientation E =
      Orientation.reindex ℝ E (TauCeti.complexRealIndexEquiv _) b.complexToReal.orientation := by
  rw [TauCeti.complexOrientation, orientation_complexToReal_eq (finBasis ℂ E) b]

/-- A complex basis indexed by `Fin m`, where `m` is the complex dimension, computes the canonical
real orientation after identifying the index types `Fin (2 * m)` and
`Fin (2 * finrank ℂ E)`. -/
theorem complexOrientation_eq_reindex {m : ℕ} (c : Basis (Fin m) ℂ E) (h : m = finrank ℂ E) :
    Orientation.reindex ℝ E (TauCeti.complexRealIndexEquiv m) c.complexToReal.orientation =
      Orientation.reindex ℝ E (finCongr (by rw [h])) (TauCeti.complexOrientation E) := by
  rw [(c.reindex (finCongr h)).complexOrientation_eq]
  simp only [← orientation_reindex, complexToReal_reindex]
  congr 1
  refine eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv _).surjective j
  simp

end Module.Basis

namespace TauCeti

/-! ### The real family underlying a complex family -/

section Family

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {m n : ℕ}

/-- The real family `(v₀, I • v₀, v₁, I • v₁, …)` underlying a family `v` of `n` vectors of a
complex vector space, in the order of `TauCeti.complexRealIndexEquiv`. For a complex basis `b` it is
the real basis `b.complexToReal` in that order
(`Module.Basis.coe_complexToReal_reindex_complexRealIndexEquiv`). -/
noncomputable def complexToRealFamily (v : Fin n → E) : Fin (2 * n) → E := fun j ↦
  Complex.basisOneI ((complexRealIndexEquiv n).symm j).2 • v ((complexRealIndexEquiv n).symm j).1

/-- The entry of `TauCeti.complexToRealFamily v` at position `2 * i + k` is `v i` for `k = 0` and
`I • v i` for `k = 1`. -/
@[simp]
theorem complexToRealFamily_complexRealIndexEquiv (v : Fin n → E) (i : Fin n) (k : Fin 2) :
    complexToRealFamily v (complexRealIndexEquiv n (i, k)) = Complex.basisOneI k • v i := by
  simp [complexToRealFamily]

/-- At even index `2 * i`, `TauCeti.complexToRealFamily v` equals `v i`. -/
@[simp]
theorem complexToRealFamily_even (v : Fin n → E) (i : Fin n) :
    complexToRealFamily v ⟨2 * (i : ℕ), by omega⟩ = v i := by
  rw [← complexRealIndexEquiv_zero, complexToRealFamily_complexRealIndexEquiv]
  simp

/-- At odd index `2 * i + 1`, `TauCeti.complexToRealFamily v` equals `I • v i`. -/
@[simp]
theorem complexToRealFamily_odd (v : Fin n → E) (i : Fin n) :
    complexToRealFamily v ⟨2 * (i : ℕ) + 1, by omega⟩ = Complex.I • v i := by
  rw [← complexRealIndexEquiv_one, complexToRealFamily_complexRealIndexEquiv]
  simp

/-- The real family underlying a complex basis is its real basis `b.complexToReal`, listed as
`(b₀, I • b₀, b₁, I • b₁, …)`. -/
theorem _root_.Module.Basis.coe_complexToReal_reindex_complexRealIndexEquiv [Module ℝ E]
    [IsScalarTower ℝ ℂ E] (b : Basis (Fin n) ℂ E) :
    ⇑(b.complexToReal.reindex (complexRealIndexEquiv n)) = complexToRealFamily ⇑b := by
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv n).surjective j
  simp

/-- Taking the underlying real family commutes with complex-linear maps. -/
theorem complexToRealFamily_comp (f : E →ₗ[ℂ] F) (v : Fin n → E) :
    complexToRealFamily (f ∘ v) = f ∘ complexToRealFamily v := by
  funext j
  simp [complexToRealFamily]

/-- The real family underlying an appended family is the appended real families, up to the
identification `2 * m + 2 * n = 2 * (m + n)` of index types. -/
theorem append_complexToRealFamily (u : Fin m → E) (v : Fin n → E) :
    Fin.append (complexToRealFamily u) (complexToRealFamily v) =
      complexToRealFamily (Fin.append u v) ∘ Fin.cast (by ring) := by
  funext j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv m).surjective j
    rw [Fin.append_left, Function.comp_apply,
      show Fin.cast _ (Fin.castAdd (2 * n) (complexRealIndexEquiv m (i, k))) =
        complexRealIndexEquiv (m + n) (Fin.castAdd n i, k) from Fin.ext (by simp)]
    simp
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv n).surjective j
    rw [Fin.append_right, Function.comp_apply,
      show Fin.cast _ (Fin.natAdd (2 * m) (complexRealIndexEquiv n (i, k))) =
        complexRealIndexEquiv (m + n) (Fin.natAdd m i, k) from Fin.ext (by simp; ring)]
    simp

end Family

end TauCeti

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]

/-- A complex-linear equivalence transports the canonical real orientation of its source to that
of its target, after identifying the index types through the equality of complex dimensions. -/
theorem map_complexOrientation (f : E ≃ₗ[ℂ] F) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) =
      Orientation.reindex ℝ F (finCongr (by rw [f.finrank_eq])) (complexOrientation F) := by
  set b := finBasis ℂ E
  rw [b.complexOrientation_eq, Orientation.map_reindex, ← Basis.orientation_map,
    ← Basis.complexToReal_map, (b.map f).complexOrientation_eq_reindex f.finrank_eq]

/-- Complex-linear automorphisms preserve the canonical real orientation. -/
@[simp]
theorem map_complexOrientation_self (f : E ≃ₗ[ℂ] E) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) = complexOrientation E := by
  simpa using f.map_complexOrientation

end LinearEquiv

/-! ### Conjugate-linear equivalences -/

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- A conjugate-linear equivalence `f : E → F` carries the canonical real orientation of `E` to
`(-1) ^ n` times that of `F`, where `n` is the complex dimension. In the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` of `E`, `f` sends `bᵢ` to `f bᵢ` but `I • bᵢ` to `-(I • f bᵢ)`, so it
reverses one real direction in each complex line. -/
theorem map_restrictScalarsₛₗ_complexOrientation (f : E ≃ₛₗ[starRingEnd ℂ] F) :
    Orientation.map _ (f.restrictScalarsₛₗ ℝ) (complexOrientation E) =
      (-1 : ℝˣ) ^ finrank ℂ E •
        Orientation.reindex ℝ F
          (finCongr (by rw [← finrank_real_eq_two_mul_finrank_complex,
            ← finrank_real_eq_two_mul_finrank_complex, (f.restrictScalarsₛₗ ℝ).finrank_eq]))
          (complexOrientation F) := by
  set b := finBasis ℂ E
  -- The sign `-1` on each vector `I • f bᵢ` of the real basis of `F`.
  set s : Fin (finrank ℂ E) × Fin 2 → ℝˣ := fun ik ↦ if ik.2 = 0 then 1 else -1
  -- The central comparison: `f` sends the real basis `(bᵢ, I • bᵢ)` of `E` to the real basis
  -- `(f bᵢ, I • f bᵢ)` of `F` with these signs, as `f (I • bᵢ) = -(I • f bᵢ)`.
  have hbasis :
      b.complexToReal.map (f.restrictScalarsₛₗ ℝ) = (b.mapₛₗ f).complexToReal.unitsSMul s :=
    Basis.eq_of_apply_eq fun ⟨i, k⟩ ↦ by
      fin_cases k <;> simp [s, Basis.unitsSMul_apply, map_smulₛₗ]
  have hs : (∏ ik, s ik)⁻¹ = (-1 : ℝˣ) ^ finrank ℂ E := by
    simp [s, Fintype.prod_prod_type, Fin.prod_univ_two, ← inv_pow]
  rw [b.complexOrientation_eq, Orientation.map_reindex, ← Basis.orientation_map, hbasis,
    Basis.orientation_unitsSMul, hs, ← (b.mapₛₗ f).complexOrientation_eq_reindex f.finrank_eqₛₗ]
  exact Orientation.reindex_units_smul _ _ _

/-- A conjugate-linear automorphism multiplies the canonical real orientation by `(-1) ^ n`, where
`n` is the complex dimension. -/
@[simp]
theorem map_restrictScalarsₛₗ_complexOrientation_self (f : E ≃ₛₗ[starRingEnd ℂ] E) :
    Orientation.map _ (f.restrictScalarsₛₗ ℝ) (complexOrientation E) =
      (-1 : ℝˣ) ^ finrank ℂ E • complexOrientation E := by
  simpa using f.map_restrictScalarsₛₗ_complexOrientation

/-- The real determinant of a conjugate-linear automorphism of a complex vector space of complex
dimension `n` has the sign of `(-1) ^ n`. -/
theorem neg_one_pow_mul_det_restrictScalarsₛₗ_pos (f : E ≃ₛₗ[starRingEnd ℂ] E) :
    0 < (-1) ^ finrank ℂ E * LinearMap.det (f.restrictScalarsₛₗ ℝ : E →ₗ[ℝ] E) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have h := (Orientation.map_units_smul_eq_iff_det_mul_pos (complexOrientation E)
    (f.restrictScalarsₛₗ ℝ) 1 ((-1) ^ finrank ℂ E)
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])).mp
    (by rw [one_smul, map_restrictScalarsₛₗ_complexOrientation_self])
  simpa using h

end LinearEquiv

namespace TauCeti

/-- On `ℂ`, the canonical real orientation is Mathlib's standard orientation, given by the basis
`(1, I)`. -/
theorem reindex_complexOrientation_complex :
    Orientation.reindex ℝ ℂ (finCongr (by simp)) (complexOrientation ℂ) = Complex.orientation := by
  set b : Basis (Fin (finrank ℂ ℂ)) ℂ ℂ :=
    (Basis.singleton (Fin 1) ℂ).reindex (finCongr (finrank_self ℂ).symm)
  rw [b.complexOrientation_eq, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
    Complex.orientation]
  congr 1
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ :=
    ((complexRealIndexEquiv (finrank ℂ ℂ)).trans (finCongr (by simp))).surjective j
  have hi : (i : ℕ) = 0 := by simpa using i.isLt
  have hk : finCongr (by simp) (complexRealIndexEquiv _ (i, k)) = k := Fin.ext (by simp [hi])
  rw [Equiv.trans_apply, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply, hk]
  simp [b]

/-! ### Products -/

section Prod

-- `Module.Finite ℝ E` follows from the scalar tower, but `Orientation.prod` takes it as an
-- instance argument.
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [Module.Finite ℝ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [Module.Finite ℝ F]

/-- The ordered product of the canonical orientations of `E` and `F` is the canonical orientation
of `E × F`, after identifying the index types through `finrank ℂ (E × F) = finrank ℂ E +
finrank ℂ F`. -/
theorem prod_complexOrientation :
    (complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
        finrank_real_eq_two_mul_finrank_complex =
      Orientation.reindex ℝ (E × F) (finCongr (by rw [finrank_prod]; ring))
        (complexOrientation (E × F)) := by
  set b := finBasis ℂ E
  set c := finBasis ℂ F
  set d : Basis (Fin (finrank ℂ (E × F))) ℂ (E × F) :=
    (b.prod c).reindex (finSumFinEquiv.trans (finCongr finrank_prod.symm))
  rw [b.complexOrientation_eq, c.complexOrientation_eq, d.complexOrientation_eq,
    ← Basis.orientation_reindex, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
    ← Basis.orientation_reindex, Orientation.prod_basis_orientation]
  congr 1
  -- Both real bases list `(b₀, 0), (I • b₀, 0), …` and then `(0, c₀), (0, I • c₀), …`.
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv _).surjective j
    simp only [Basis.reindex_apply, Basis.prod_apply, finCongr_symm, finCongr_apply]
    rw [show (complexRealIndexEquiv _).symm _ = (Fin.cast finrank_prod.symm (Fin.castAdd _ i), k)
      from (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))]
    simp [d]
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv _).surjective j
    simp only [Basis.reindex_apply, Basis.prod_apply, finCongr_symm, finCongr_apply]
    rw [show (complexRealIndexEquiv _).symm _ = (Fin.cast finrank_prod.symm (Fin.natAdd _ i), k)
      from (Equiv.symm_apply_eq _).2 (Fin.ext (by simp; ring))]
    simp [d]

/-- Exchanging the factors carries the product of the canonical orientations of `E` and `F` to the
product of those of `F` and `E`, with no sign, since both real dimensions are even. -/
theorem map_prodComm_prod_complexOrientation :
    Orientation.map _ (LinearEquiv.prodComm ℝ E F)
        ((complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) =
      Orientation.reindex ℝ (F × E) (finCongr (add_comm _ _))
        ((complexOrientation F).prod (complexOrientation E) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) :=
  Orientation.map_prodComm_prod_of_even _ _ _ _ ((even_two_mul _).mul_right _)

variable {G H K : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G] [Module.Finite ℝ G] [AddCommGroup H] [Module ℂ H] [Module ℝ H]
  [IsScalarTower ℝ ℂ H] [FiniteDimensional ℂ H] [Module.Finite ℝ H] [AddCommGroup K] [Module ℂ K]
  [Module ℝ K] [IsScalarTower ℝ ℂ K] [FiniteDimensional ℂ K] [Module.Finite ℝ K]

/-- A complex-linear equivalence `E × F ≃ G × H` carries the product of the canonical orientations
of `E` and `F` to the product of those of `G` and `H`, after identifying the index types through
the equality of dimensions. -/
theorem _root_.LinearEquiv.map_prod_complexOrientation (f : (E × F) ≃ₗ[ℂ] (G × H)) :
    Orientation.map _ (f.restrictScalars ℝ)
        ((complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) =
      Orientation.reindex ℝ (G × H) (finCongr (by
          have := f.finrank_eq
          simp only [finrank_prod] at this
          omega))
        ((complexOrientation G).prod (complexOrientation H) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) := by
  rw [prod_complexOrientation, Orientation.map_reindex, f.map_complexOrientation,
    prod_complexOrientation]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

/-- A complex-linear equivalence `E × F ≃ G × (H × K)` carries the product of the canonical
orientations of `E` and `F` to the iterated product of those of `G`, `H` and `K`, after identifying
the index types through the equality of dimensions. -/
theorem _root_.LinearEquiv.map_prod_prod_complexOrientation (f : (E × F) ≃ₗ[ℂ] (G × (H × K))) :
    Orientation.map _ (f.restrictScalars ℝ)
        ((complexOrientation E).prod (complexOrientation F) finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex) =
      Orientation.reindex ℝ (G × (H × K)) (finCongr (by
          have := f.finrank_eq
          simp only [finrank_prod] at this
          omega))
        ((complexOrientation G).prod
          ((complexOrientation H).prod (complexOrientation K)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by simp only [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [f.map_prod_complexOrientation, prod_complexOrientation (E := H) (F := K),
    Orientation.prod_reindex_finCongr_right]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

end Prod

end TauCeti
