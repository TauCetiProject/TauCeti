/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Dual
public import TauCeti.LinearAlgebra.Determinant.Exact
public import TauCeti.LinearAlgebra.Exact
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Determinant lines of dual exact sequences

Dualizing an exact sequence `0 → A₁ → A₂ → A₃ → A₄ → A₅ → A₆ → 0` of finite-dimensional vector
spaces gives the exact sequence `0 → A₆^* → A₅^* → A₄^* → A₃^* → A₂^* → A₁^* → 0` of dual maps.
Both have six-term isomorphisms (`TauCeti.detLineSixTermEquiv`)

`det A₂ ⊗ (det A₅)^* ≃ (det A₁ ⊗ (det A₄)^*) ⊗ (det A₃ ⊗ (det A₆)^*)`,
`det A₅^* ⊗ (det A₂^*)^* ≃ (det A₆^* ⊗ (det A₃^*)^*) ⊗ (det A₄^* ⊗ (det A₁^*)^*)`,

and the pairings `det (V^*) ≃ (det V)^*` identify each tensor `det Y^* ⊗ (det X^*)^*` occurring
in the second with the tensor `det X ⊗ (det Y)^*` occurring in the first
(`TauCeti.detLineDualTMulDualEquiv`). Read through these identifications, and after exchanging the
two factors of the target, the two isomorphisms agree up to the sign

`(-1) ^ ((a₁ + a₂) (a₂ + a₃) + (a₄ + a₅) (a₅ + a₆))`, where `aᵢ = dim Aᵢ`

(`TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv`). The same holds for any exact sequence
identified with the dual sequence by isomorphisms commuting with the maps
(`TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv_congr`). This is how the kernel–cokernel
sequence of `f^* ∘ g^*` is compared with that of `g ∘ f`, for the compatibility of the composition
law of determinant lines with dual maps.

The sign is a Koszul sign of block exchanges. With `rᵢ` the rank of the `i`-th map, the sequence
has adapted bases `(f₁ b₁, v)`, `(f₂ v, w)`, `(f₃ w, x)` and `(f₄ x, y)` of `A₂`, …, `A₅`, with
`b₁` a basis of `A₁` and `f₅ y` one of `A₆`. The dual maps send the dual bases blockwise to dual
bases, in the opposite order, so the exterior products evaluating the six-term isomorphism of the
dual sequence pair with those of the sequence to `(-1) ^ (a₁ r₂)`, `(-1) ^ (r₂ r₃)`,
`(-1) ^ (r₃ r₄)` and `(-1) ^ (r₄ a₆)`. Their product is the sign above, since
`a₂ = a₁ + r₂`, `a₃ = r₂ + r₃`, `a₄ = r₃ + r₄` and `a₅ = r₄ + a₆`.

## Main results

* `TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv`: the six-term isomorphism of the dual
  sequence is that of the sequence, up to the sign above.
* `TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv_congr`: the same for a sequence identified
  with the dual sequence.

## References

* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. **118** (2016), 203–268, arXiv:1304.6368 (dualization of
  determinant lines).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable {K : Type*} [Field K]

section Pairing

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The exterior product of the dual basis of `c` pairs with that of `c` to `1`. -/
private theorem detLineDualEquiv_of_coe_eq_dualBasis {n : ℕ} (c : Basis (Fin n) K V)
    {x : detLine K (Dual K V)} {y : detLine K V}
    (hx : (x : ExteriorAlgebra K (Dual K V)) = ExteriorAlgebra.ιMulti K n c.dualBasis)
    (hy : (y : ExteriorAlgebra K V) = ExteriorAlgebra.ιMulti K n c) :
    detLineDualEquiv K V x y = 1 := by
  rw [detLineDualEquiv_apply_of_coe_eq_ιMulti (finrank_eq_card_basis c |>.trans
    (Fintype.card_fin n)) rfl hx hy]
  convert Matrix.det_one (R := K) (n := Fin n)
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply]

/-- The exterior product of the dual basis of `c : Fin (p + q) → V` with its two blocks exchanged,
the last `q` functionals first, pairs with that of `c` to `(-1) ^ (p * q)`. The blocks may be
renumbered along `Fin.cast`. -/
private theorem detLineDualEquiv_of_coe_eq_dualBasis_append {p q n₁ n₂ : ℕ}
    (c : Basis (Fin (p + q)) K V) (h₁ : n₁ = q) (h₂ : n₂ = p)
    {x : detLine K (Dual K V)} {y : detLine K V}
    (hx : (x : ExteriorAlgebra K (Dual K V)) = ExteriorAlgebra.ιMulti K (n₁ + n₂)
      (Fin.append ((c.dualBasis ∘ Fin.natAdd p) ∘ Fin.cast h₁)
        ((c.dualBasis ∘ Fin.castAdd q) ∘ Fin.cast h₂)))
    (hy : (y : ExteriorAlgebra K V) = ExteriorAlgebra.ιMulti K (p + q) c) :
    detLineDualEquiv K V x y = (-1) ^ (p * q) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : detLine K (Dual K V),
      (x₀ : ExteriorAlgebra K (Dual K V)) = ExteriorAlgebra.ιMulti K (p + q) c.dualBasis :=
    ⟨exteriorPower.ιMulti K _ (c.dualBasis ∘ Fin.cast (by
      rw [Module.dual_finrank_eq, finrank_eq_card_basis c, Fintype.card_fin])),
      by rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_comp_cast]⟩
  have hx' : x = (-1 : K) ^ (p * q) • x₀ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, hx, hx₀, ExteriorAlgebra.ιMulti_append_comp_cast,
      ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 2
    exact (Fin.append_castAdd_natAdd (f := c.dualBasis))
  rw [hx', map_smul, LinearMap.smul_apply, detLineDualEquiv_of_coe_eq_dualBasis c hx₀ hy,
    smul_eq_mul, mul_one]

omit [FiniteDimensional K V] in
/-- Renumbering both blocks of a concatenation along `Fin.cast` does not change its exterior
product. -/
private theorem ιMulti_append_comp_cast_eq {m n m' n' : ℕ} (x : Fin m → V) (y : Fin n → V)
    (h₁ : m' = m) (h₂ : n' = n) :
    ExteriorAlgebra.ιMulti K (m' + n') (Fin.append (x ∘ Fin.cast h₁) (y ∘ Fin.cast h₂)) =
      ExteriorAlgebra.ιMulti K (m + n) (Fin.append x y) := by
  rw [ExteriorAlgebra.ιMulti_append_comp_cast, ExteriorAlgebra.ιMulti_mul_ιMulti]

omit [FiniteDimensional K V] in
/-- An exterior product of `n = dim V` vectors as an element of the determinant line. -/
private theorem exists_coe_eq_ιMulti {n : ℕ} (h : finrank K V = n) (v : Fin n → V) :
    ∃ x : detLine K V, (x : ExteriorAlgebra K V) = ExteriorAlgebra.ιMulti K n v :=
  ⟨exteriorPower.ιMulti K _ (v ∘ Fin.cast h),
    by rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_comp_cast]⟩

omit [FiniteDimensional K V] in
/-- The exterior product of a basis `c = (p, q)` of `V` as an element of the determinant line,
also written with both blocks renumbered along `Fin.cast`. -/
private theorem exists_coe_eq_ιMulti_append {m n m' n' : ℕ} (c : Basis (Fin (m + n)) K V)
    {p : Fin m → V} {q : Fin n → V} (hc : ⇑c = Fin.append p q) (h₁ : m' = m) (h₂ : n' = n) :
    ∃ x : detLine K V, (x : ExteriorAlgebra K V) = ExteriorAlgebra.ιMulti K (m + n) c ∧
      (x : ExteriorAlgebra K V) =
        ExteriorAlgebra.ιMulti K (m' + n') (Fin.append (p ∘ Fin.cast h₁) (q ∘ Fin.cast h₂)) := by
  obtain ⟨x, hx⟩ := exists_coe_eq_ιMulti ((finrank_eq_card_basis c).trans (Fintype.card_fin _)) c
  exact ⟨x, hx, by rw [hx, hc, ιMulti_append_comp_cast_eq]⟩

/-- For a basis `c` of `V` of length `p + q`, the exterior product of the last `q` and then the
first `p` vectors of the dual basis, renumbered along `Fin.cast`, as an element of `det (V^*)`:
it pairs with the exterior product of `c` to `(-1) ^ (p * q)`. -/
private theorem exists_coe_eq_ιMulti_append_dualBasis {p q n₁ n₂ : ℕ}
    (c : Basis (Fin (p + q)) K V) (h₁ : n₁ = q) (h₂ : n₂ = p) {G : Fin n₁ → Dual K V}
    {H : Fin n₂ → Dual K V} (hG : ∀ j, G j = c.dualBasis (Fin.natAdd p (Fin.cast h₁ j)))
    (hH : ∀ j, H j = c.dualBasis (Fin.castAdd q (Fin.cast h₂ j))) {y : detLine K V}
    (hy : (y : ExteriorAlgebra K V) = ExteriorAlgebra.ιMulti K (p + q) c) :
    ∃ x : detLine K (Dual K V),
      (x : ExteriorAlgebra K (Dual K V)) = ExteriorAlgebra.ιMulti K (n₁ + n₂) (Fin.append G H) ∧
        detLineDualEquiv K V x y = (-1) ^ (p * q) := by
  obtain ⟨x, hx⟩ := exists_coe_eq_ιMulti (V := Dual K V) (by
    rw [Module.dual_finrank_eq, finrank_eq_card_basis c, Fintype.card_fin, h₁, h₂, add_comm])
    (Fin.append G H)
  refine ⟨x, hx, detLineDualEquiv_of_coe_eq_dualBasis_append c h₁ h₂ ?_ hy⟩
  rw [hx]
  congr 2
  exacts [funext hG, funext hH]

end Pairing

section DualBasis

variable {B C : Type*} [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  (g : B →ₗ[K] C)

/-- For bases `c = (c', c'')` of `B` and `e` of `C` with `g` killing `c'` and sending `c''` to
`e`, the dual map `g^*` sends the dual basis of `e` to the second block of that of `c`. -/
private theorem dualMap_dualBasis_eq_natAdd {m n : ℕ} (c : Basis (Fin (m + n)) K B)
    (e : Basis (Fin n) K C) (hl : ∀ i, g (c (Fin.castAdd n i)) = 0)
    (hr : ∀ i, g (c (Fin.natAdd m i)) = e i) (j : Fin n) :
    g.dualMap (e.dualBasis j) = c.dualBasis (Fin.natAdd m j) := by
  refine c.ext fun i ↦ ?_
  rw [Basis.dualBasis_apply_self]
  induction i using Fin.addCases with
  | left i => simp [hl, Fin.castAdd_ne_natAdd]
  | right i => simp [Finsupp.single_apply, hr]

/-- For bases `c = (c', c'')` of `B` and `e = (e', e'')` of `C` with `g` killing `c'` and sending
`c''` to `e'`, the dual map `g^*` sends the first block of the dual basis of `e` to the second
block of that of `c`. -/
private theorem dualMap_dualBasis_castAdd_eq_natAdd {m n k : ℕ} (c : Basis (Fin (m + n)) K B)
    (e : Basis (Fin (n + k)) K C) (hl : ∀ i, g (c (Fin.castAdd n i)) = 0)
    (hr : ∀ i, g (c (Fin.natAdd m i)) = e (Fin.castAdd k i)) (j : Fin n) :
    g.dualMap (e.dualBasis (Fin.castAdd k j)) = c.dualBasis (Fin.natAdd m j) := by
  refine c.ext fun i ↦ ?_
  rw [Basis.dualBasis_apply_self]
  induction i using Fin.addCases with
  | left i => simp [hl, Fin.castAdd_ne_natAdd]
  | right i => simp [Finsupp.single_apply, hr]

/-- For bases `c` of `B` and `e = (e', e'')` of `C` with `g` sending `c` to `e'`, the dual map
`g^*` sends the first block of the dual basis of `e` to the dual basis of `c`. -/
private theorem dualMap_dualBasis_castAdd {m k : ℕ} (c : Basis (Fin m) K B)
    (e : Basis (Fin (m + k)) K C) (h : ∀ i, g (c i) = e (Fin.castAdd k i)) (j : Fin m) :
    g.dualMap (e.dualBasis (Fin.castAdd k j)) = c.dualBasis j := by
  refine c.ext fun i ↦ ?_
  rw [Basis.dualBasis_apply_self]
  simp [Finsupp.single_apply, h]

end DualBasis

section SixTerm

variable {A₁ A₂ A₃ A₄ A₅ A₆ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂]
  [Module K A₂] [AddCommGroup A₃] [Module K A₃] [AddCommGroup A₄] [Module K A₄]
  [AddCommGroup A₅] [Module K A₅] [AddCommGroup A₆] [Module K A₆]
  {f₁ : A₁ →ₗ[K] A₂} {f₂ : A₂ →ₗ[K] A₃} {f₃ : A₃ →ₗ[K] A₄} {f₄ : A₄ →ₗ[K] A₅}
  {f₅ : A₅ →ₗ[K] A₆} [FiniteDimensional K A₁] [FiniteDimensional K A₂] [FiniteDimensional K A₃]
  [FiniteDimensional K A₄] [FiniteDimensional K A₅] [FiniteDimensional K A₆]
  (hf₁ : Function.Injective f₁) (h₁₂ : Function.Exact f₁ f₂) (h₂₃ : Function.Exact f₂ f₃)
  (h₃₄ : Function.Exact f₃ f₄) (h₄₅ : Function.Exact f₄ f₅) (hf₅ : Function.Surjective f₅)

/-- The comparison of `TauCeti.detLineSixTermEquiv` for a six-term exact sequence and for its
dual, given families evaluating both (as in `TauCeti.detLineSixTermEquiv_tmul`) whose exterior
products pair to signs: `βD` with `ε`, `γD` with `δ`, `δD` with `γ` and `εD` with `β`, and the
first exterior products of each sequence to `1` with the last ones of the other. -/
private theorem detLineSixTermEquiv_detLineDualTMulDualEquiv_of_pairing
    (u : Fin (finrank K A₁) → A₁) (v : Fin (finrank K (LinearMap.range f₂)) → A₂)
    (w : Fin (finrank K (LinearMap.range f₃)) → A₃)
    (x : Fin (finrank K (LinearMap.range f₄)) → A₄) (y : Fin (finrank K A₆) → A₅)
    (uD : Fin (finrank K (Dual K A₆)) → Dual K A₆)
    (vD : Fin (finrank K (LinearMap.range f₄.dualMap)) → Dual K A₅)
    (wD : Fin (finrank K (LinearMap.range f₃.dualMap)) → Dual K A₄)
    (xD : Fin (finrank K (LinearMap.range f₂.dualMap)) → Dual K A₃)
    (yD : Fin (finrank K (Dual K A₁)) → Dual K A₂)
    {β : detLine K A₂} (hβ : (β : ExteriorAlgebra K A₂) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₁ ∘ u) v))
    {γ : detLine K A₃} (hγ : (γ : ExteriorAlgebra K A₃) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₂ ∘ v) w))
    {δ : detLine K A₄} (hδ : (δ : ExteriorAlgebra K A₄) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₃ ∘ w) x))
    {ε : detLine K A₅} (hε : (ε : ExteriorAlgebra K A₅) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₄ ∘ x) y))
    {βD : detLine K (Dual K A₅)} (hβD : (βD : ExteriorAlgebra K (Dual K A₅)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₅.dualMap ∘ uD) vD))
    {γD : detLine K (Dual K A₄)} (hγD : (γD : ExteriorAlgebra K (Dual K A₄)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₄.dualMap ∘ vD) wD))
    {δD : detLine K (Dual K A₃)} (hδD : (δD : ExteriorAlgebra K (Dual K A₃)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₃.dualMap ∘ wD) xD))
    {εD : detLine K (Dual K A₂)} (hεD : (εD : ExteriorAlgebra K (Dual K A₂)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (f₂.dualMap ∘ xD) yD))
    (hα : detLineDualEquiv K A₆ (exteriorPower.ιMulti K _ uD)
      (exteriorPower.ιMulti K _ (f₅ ∘ y)) = 1)
    (hαD : detLineDualEquiv K A₁ (exteriorPower.ιMulti K _ (f₁.dualMap ∘ yD))
      (exteriorPower.ιMulti K _ u) = 1)
    {k₂ k₃ k₄ k₅ : ℕ} (pβ : detLineDualEquiv K A₅ βD ε = (-1) ^ k₅)
    (pγ : detLineDualEquiv K A₄ γD δ = (-1) ^ k₄) (pδ : detLineDualEquiv K A₃ δD γ = (-1) ^ k₃)
    (pε : detLineDualEquiv K A₂ εD β = (-1) ^ k₂)
    (z : detLine K (Dual K A₅) ⊗[K] Dual K (detLine K (Dual K A₂))) :
    detLineSixTermEquiv hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅ (detLineDualTMulDualEquiv K A₂ A₅ z) =
      (-1 : K) ^ (k₂ + k₃ + k₄ + k₅) •
        TensorProduct.comm K _ _ (TensorProduct.congr (detLineDualTMulDualEquiv K A₃ A₆)
          (detLineDualTMulDualEquiv K A₁ A₄)
          (detLineSixTermEquiv (LinearMap.dualMap_injective_of_surjective hf₅) h₄₅.dualMap
            h₃₄.dualMap h₂₃.dualMap h₁₂.dualMap (LinearMap.dualMap_surjective_of_injective hf₁)
            z)) := by
  have hsq (n : ℕ) : (-1 : K) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  -- The functionals normalized as `TauCeti.detLineSixTermEquiv_tmul` requires, for both sequences,
  -- and the functional `φD` on `det (A₂^*)` pairing with `β`.
  set ψ : Dual K (detLine K A₄) := (-1 : K) ^ k₄ • detLineDualEquiv K A₄ γD
  set ψD : Dual K (detLine K (Dual K A₃)) :=
    (-1 : K) ^ k₃ • (detLineDualEquiv K A₃).dualMap (Dual.eval K _ γ)
  set χD : Dual K (detLine K (Dual K A₁)) :=
    (detLineDualEquiv K A₁).dualMap (Dual.eval K _ (exteriorPower.ιMulti K _ u))
  set φD : Dual K (detLine K (Dual K A₂)) := (detLineDualEquiv K A₂).dualMap (Dual.eval K _ β)
  have hψ : ψ δ = 1 := by
    rw [LinearMap.smul_apply, pγ, smul_eq_mul, hsq]
  have hψD : ψD δD = 1 := by
    rw [LinearMap.smul_apply, LinearEquiv.dualMap_apply, Dual.eval_apply, pδ, smul_eq_mul, hsq]
  have hχD : χD (exteriorPower.ιMulti K _ (f₁.dualMap ∘ yD)) = 1 := by
    rw [LinearEquiv.dualMap_apply, Dual.eval_apply, hαD]
  have hφD : φD εD = (-1) ^ k₂ := by
    rw [LinearEquiv.dualMap_apply, Dual.eval_apply, pε]
  -- The identity on `βD ⊗ φD`.
  have key : detLineSixTermEquiv hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅
        (detLineDualTMulDualEquiv K A₂ A₅ (βD ⊗ₜ φD)) =
      (-1 : K) ^ (k₂ + k₃ + k₄ + k₅) •
        TensorProduct.comm K _ _ (TensorProduct.congr (detLineDualTMulDualEquiv K A₃ A₆)
          (detLineDualTMulDualEquiv K A₁ A₄)
          (detLineSixTermEquiv (LinearMap.dualMap_injective_of_surjective hf₅) h₄₅.dualMap
            h₃₄.dualMap h₂₃.dualMap h₁₂.dualMap (LinearMap.dualMap_surjective_of_injective hf₁)
            (βD ⊗ₜ φD))) := by
    rw [detLineDualTMulDualEquiv_tmul_dualMap_eval,
      detLineSixTermEquiv_tmul hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅ _ _ _ _ _ hβ hγ hδ hε _ hψ hα,
      detLineSixTermEquiv_tmul _ _ _ _ _ _ _ _ _ _ _ hβD hγD hδD hεD φD hψD hχD, hφD, pβ,
      show ψD = _ • _ from rfl, show χD = (detLineDualEquiv K A₁).dualMap
        (Dual.eval K _ (exteriorPower.ιMulti K _ u)) from rfl]
    simp only [LinearEquiv.map_smul, TensorProduct.congr_tmul, TensorProduct.tmul_smul,
      detLineDualTMulDualEquiv_tmul_dualMap_eval, TensorProduct.comm_tmul,
      ← TensorProduct.smul_tmul', smul_smul]
    -- The Koszul signs: `k₅ + k₄` against `k₂ + k₃ + k₄ + k₅ + k₂ + k₃`.
    have hs : (-1 : K) ^ (k₂ + k₃ + k₄ + k₅) * ((-1) ^ k₂ * (-1) ^ k₃) = (-1) ^ k₅ * (-1) ^ k₄ := by
      simp only [← pow_add]
      rw [show k₂ + k₃ + k₄ + k₅ + (k₂ + k₃) = k₅ + k₄ + 2 * (k₂ + k₃) by ring, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [hs, show ψ = (-1 : K) ^ k₄ • detLineDualEquiv K A₄ γD from rfl,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  -- It extends by linearity: `βD` spans `det (A₅^*)` and `φD` spans the dual of `det (A₂^*)`,
  -- since both pair to signs.
  have hβD0 : βD ≠ 0 := by
    rintro rfl
    rw [map_zero, LinearMap.zero_apply] at pβ
    exact pow_ne_zero (M₀ := K) _ (neg_ne_zero.2 one_ne_zero) pβ.symm
  have hφD0 : φD ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at hφD
    exact pow_ne_zero (M₀ := K) _ (neg_ne_zero.2 one_ne_zero) hφD.symm
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    rw [LinearEquiv.map_add, LinearEquiv.map_add, h₁, h₂, LinearEquiv.map_add,
      LinearEquiv.map_add, LinearEquiv.map_add, smul_add]
  | tmul a b =>
    have h₅ : finrank K (detLine K (Dual K A₅)) = 1 := finrank_detLine K (Dual K A₅)
    have h₂ : finrank K (Dual K (detLine K (Dual K A₂))) = 1 := by
      rw [Module.dual_finrank_eq]
      exact finrank_detLine K (Dual K A₂)
    obtain ⟨s, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' βD hβD0).1 h₅ a
    obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' φD hφD0).1 h₂ b
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    simp only [LinearEquiv.map_smul, key, smul_smul]
    rw [mul_comm (t * s)]

/-- `TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv`, given bases adapted to the sequence:
a basis `b₁` of `A₁`, bases `c₂ = (f₁ ∘ b₁, v)`, `c₃ = (f₂ ∘ v, w)`, `c₄ = (f₃ ∘ w, x)` and
`c₅ = (f₄ ∘ x, y)` of `A₂`, …, `A₅`, and the basis `b₆ = f₅ ∘ y` of `A₆`, with the sign written in
terms of their lengths. -/
private theorem detLineSixTermEquiv_detLineDualTMulDualEquiv_of_basis {a₁ r₂ r₃ r₄ a₆ : ℕ}
    (ha₁ : finrank K A₁ = a₁) (hr₂ : finrank K (LinearMap.range f₂) = r₂)
    (hr₃ : finrank K (LinearMap.range f₃) = r₃) (hr₄ : finrank K (LinearMap.range f₄) = r₄)
    (ha₆ : finrank K A₆ = a₆) (b₁ : Basis (Fin a₁) K A₁) (b₆ : Basis (Fin a₆) K A₆)
    {v : Fin r₂ → A₂} {w : Fin r₃ → A₃} {x : Fin r₄ → A₄} {y : Fin a₆ → A₅}
    (c₂ : Basis (Fin (a₁ + r₂)) K A₂) (hc₂ : ⇑c₂ = Fin.append (f₁ ∘ b₁) v)
    (c₃ : Basis (Fin (r₂ + r₃)) K A₃) (hc₃ : ⇑c₃ = Fin.append (f₂ ∘ v) w)
    (c₄ : Basis (Fin (r₃ + r₄)) K A₄) (hc₄ : ⇑c₄ = Fin.append (f₃ ∘ w) x)
    (c₅ : Basis (Fin (r₄ + a₆)) K A₅) (hc₅ : ⇑c₅ = Fin.append (f₄ ∘ x) y) (hy : f₅ ∘ y = b₆)
    (z : detLine K (Dual K A₅) ⊗[K] Dual K (detLine K (Dual K A₂))) :
    detLineSixTermEquiv hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅ (detLineDualTMulDualEquiv K A₂ A₅ z) =
      (-1 : K) ^ (a₁ * r₂ + r₂ * r₃ + r₃ * r₄ + r₄ * a₆) •
        TensorProduct.comm K _ _ (TensorProduct.congr (detLineDualTMulDualEquiv K A₃ A₆)
          (detLineDualTMulDualEquiv K A₁ A₄)
          (detLineSixTermEquiv (LinearMap.dualMap_injective_of_surjective hf₅) h₄₅.dualMap
            h₃₄.dualMap h₂₃.dualMap h₁₂.dualMap (LinearMap.dualMap_surjective_of_injective hf₁)
            z)) := by
  -- The dual maps carry the dual bases blockwise: `f₅^*` sends the dual basis of `b₆` to the
  -- second block of that of `c₅`, and `f₄^*`, …, `f₁^*` send the first block of the dual basis of
  -- `c₅`, …, `c₂` to the second block of that of `c₄`, …, `c₂` and to the dual basis of `b₁`.
  have d₁ := dualMap_dualBasis_eq_natAdd f₅ c₅ b₆
    (fun i ↦ by simp [hc₅, h₄₅.apply_apply_eq_zero]) (fun i ↦ by simp [hc₅, ← hy])
  have d₂ := dualMap_dualBasis_castAdd_eq_natAdd f₄ c₄ c₅
    (fun i ↦ by simp [hc₄, h₃₄.apply_apply_eq_zero]) (fun i ↦ by simp [hc₄, hc₅])
  have d₃ := dualMap_dualBasis_castAdd_eq_natAdd f₃ c₃ c₄
    (fun i ↦ by simp [hc₃, h₂₃.apply_apply_eq_zero]) (fun i ↦ by simp [hc₃, hc₄])
  have d₄ := dualMap_dualBasis_castAdd_eq_natAdd f₂ c₂ c₃
    (fun i ↦ by simp [hc₂, h₁₂.apply_apply_eq_zero]) (fun i ↦ by simp [hc₂, hc₃])
  have d₅ := dualMap_dualBasis_castAdd f₁ b₁ c₂ (fun i ↦ by simp [hc₂])
  -- The exterior products `α`, …, `ε` evaluating the six-term isomorphism of the sequence, written
  -- with the families renumbered by the dimensions.
  have hD₁ : finrank K (Dual K A₁) = a₁ := by rw [Module.dual_finrank_eq, ha₁]
  have hD₆ : finrank K (Dual K A₆) = a₆ := by rw [Module.dual_finrank_eq, ha₆]
  have hR₂ : finrank K (LinearMap.range f₂.dualMap) = r₂ := by
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, hr₂]
  have hR₃ : finrank K (LinearMap.range f₃.dualMap) = r₃ := by
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, hr₃]
  have hR₄ : finrank K (LinearMap.range f₄.dualMap) = r₄ := by
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, hr₄]
  have hα : ((exteriorPower.ιMulti K _ (b₁ ∘ Fin.cast ha₁) : detLine K A₁) :
      ExteriorAlgebra K A₁) = ExteriorAlgebra.ιMulti K a₁ b₁ := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_comp_cast]
  obtain ⟨β, hβ, hβ'⟩ := exists_coe_eq_ιMulti_append c₂ hc₂ ha₁ hr₂
  obtain ⟨γ, hγ, hγ'⟩ := exists_coe_eq_ιMulti_append c₃ hc₃ hr₂ hr₃
  obtain ⟨δ, hδ, hδ'⟩ := exists_coe_eq_ιMulti_append c₄ hc₄ hr₃ hr₄
  obtain ⟨ε, hε, hε'⟩ := exists_coe_eq_ιMulti_append c₅ hc₅ hr₄ ha₆
  -- The same for the dual sequence, built from the dual bases: each exterior product is that of a
  -- dual basis with its two blocks exchanged, and pairs with the corresponding one of the sequence
  -- to a sign.
  obtain ⟨βD, hβD, pβ⟩ := exists_coe_eq_ιMulti_append_dualBasis c₅ hD₆ hR₄
    (G := f₅.dualMap ∘ (b₆.dualBasis ∘ Fin.cast hD₆)) (fun _ ↦ d₁ _) (fun _ ↦ rfl) hε
  obtain ⟨γD, hγD, pγ⟩ := exists_coe_eq_ιMulti_append_dualBasis c₄ hR₄ hR₃
    (G := f₄.dualMap ∘ ((c₅.dualBasis ∘ Fin.castAdd a₆) ∘ Fin.cast hR₄)) (fun _ ↦ d₂ _)
    (fun _ ↦ rfl) hδ
  obtain ⟨δD, hδD, pδ⟩ := exists_coe_eq_ιMulti_append_dualBasis c₃ hR₃ hR₂
    (G := f₃.dualMap ∘ ((c₄.dualBasis ∘ Fin.castAdd r₄) ∘ Fin.cast hR₃)) (fun _ ↦ d₃ _)
    (fun _ ↦ rfl) hγ
  obtain ⟨εD, hεD, pε⟩ := exists_coe_eq_ιMulti_append_dualBasis c₂ hR₂ hD₁
    (G := f₂.dualMap ∘ ((c₃.dualBasis ∘ Fin.castAdd r₃) ∘ Fin.cast hR₂)) (fun _ ↦ d₄ _)
    (fun _ ↦ rfl) hβ
  have hαD : ((exteriorPower.ιMulti K _ (b₆.dualBasis ∘ Fin.cast hD₆) : detLine K (Dual K A₆)) :
      ExteriorAlgebra K (Dual K A₆)) = ExteriorAlgebra.ιMulti K a₆ b₆.dualBasis := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_comp_cast]
  -- The first exterior products of each sequence pair to `1` with the last ones of the other.
  have hα₆ : detLineDualEquiv K A₆ (exteriorPower.ιMulti K _ (b₆.dualBasis ∘ Fin.cast hD₆))
      (exteriorPower.ιMulti K _ (f₅ ∘ (y ∘ Fin.cast ha₆))) = 1 :=
    detLineDualEquiv_of_coe_eq_dualBasis b₆ hαD (by
      rw [exteriorPower.ιMulti_apply_coe, ← Function.comp_assoc, hy,
        ExteriorAlgebra.ιMulti_comp_cast])
  have hα₁ : detLineDualEquiv K A₁ (exteriorPower.ιMulti K _
      (f₁.dualMap ∘ ((c₂.dualBasis ∘ Fin.castAdd r₂) ∘ Fin.cast hD₁)))
      (exteriorPower.ιMulti K _ (b₁ ∘ Fin.cast ha₁)) = 1 := by
    refine detLineDualEquiv_of_coe_eq_dualBasis b₁ ?_ hα
    rw [exteriorPower.ιMulti_apply_coe, ← ExteriorAlgebra.ιMulti_comp_cast hD₁ b₁.dualBasis]
    congr 1
    funext j
    exact d₅ _
  exact detLineSixTermEquiv_detLineDualTMulDualEquiv_of_pairing hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅
    (b₁ ∘ Fin.cast ha₁) (v ∘ Fin.cast hr₂) (w ∘ Fin.cast hr₃) (x ∘ Fin.cast hr₄) (y ∘ Fin.cast ha₆)
    _ _ _ _ _ hβ' hγ' hδ' hε' hβD hγD hδD hεD hα₆ hα₁ pβ pγ pδ pε z

/-- **The six-term isomorphism of the dual sequence.** For an exact sequence
`0 → A₁ → ⋯ → A₆ → 0` of finite-dimensional vector spaces, the six-term isomorphism
`det A₂ ⊗ (det A₅)^* ≃ (det A₁ ⊗ (det A₄)^*) ⊗ (det A₃ ⊗ (det A₆)^*)` of the sequence, read on
`det A₅^* ⊗ (det A₂^*)^*` through the pairings (`TauCeti.detLineDualTMulDualEquiv`), is the
six-term isomorphism of the dual sequence `0 → A₆^* → ⋯ → A₁^* → 0` followed by the pairings on
both factors and their exchange, times `(-1) ^ ((a₁ + a₂) (a₂ + a₃) + (a₄ + a₅) (a₅ + a₆))` with
`aᵢ = dim Aᵢ`. All six spaces are assumed finite-dimensional so that the pairings are defined;
`A₂`, `A₄` and `A₆` are by exactness when the others are. -/
theorem detLineSixTermEquiv_detLineDualTMulDualEquiv
    (z : detLine K (Dual K A₅) ⊗[K] Dual K (detLine K (Dual K A₂))) :
    detLineSixTermEquiv hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅ (detLineDualTMulDualEquiv K A₂ A₅ z) =
      (-1 : K) ^ ((finrank K A₁ + finrank K A₂) * (finrank K A₂ + finrank K A₃) +
          (finrank K A₄ + finrank K A₅) * (finrank K A₅ + finrank K A₆)) •
        TensorProduct.comm K _ _ (TensorProduct.congr (detLineDualTMulDualEquiv K A₃ A₆)
          (detLineDualTMulDualEquiv K A₁ A₄)
          (detLineSixTermEquiv (LinearMap.dualMap_injective_of_surjective hf₅) h₄₅.dualMap
            h₃₄.dualMap h₂₃.dualMap h₁₂.dualMap (LinearMap.dualMap_surjective_of_injective hf₁)
            z)) := by
  -- Bases of `A₁`, of the ranges of `f₂`, `f₃`, `f₄` and of `A₆`, of lengths `a₁`, `r₂`, `r₃`,
  -- `r₄` and `a₆`.
  obtain ⟨a₁, ⟨b₁⟩⟩ : ∃ n, Nonempty (Basis (Fin n) K A₁) := ⟨_, ⟨finBasis K A₁⟩⟩
  obtain ⟨r₂, ⟨B₂⟩⟩ : ∃ n, Nonempty (Basis (Fin n) K (LinearMap.range f₂)) :=
    ⟨_, ⟨finBasis K _⟩⟩
  obtain ⟨r₃, ⟨B₃⟩⟩ : ∃ n, Nonempty (Basis (Fin n) K (LinearMap.range f₃)) :=
    ⟨_, ⟨finBasis K _⟩⟩
  obtain ⟨r₄, ⟨B₄⟩⟩ : ∃ n, Nonempty (Basis (Fin n) K (LinearMap.range f₄)) :=
    ⟨_, ⟨finBasis K _⟩⟩
  obtain ⟨a₆, ⟨b₆⟩⟩ : ∃ n, Nonempty (Basis (Fin n) K A₆) := ⟨_, ⟨finBasis K A₆⟩⟩
  have ha₁ : finrank K A₁ = a₁ := (finrank_eq_card_basis b₁).trans (Fintype.card_fin _)
  have hr₂ : finrank K (LinearMap.range f₂) = r₂ :=
    (finrank_eq_card_basis B₂).trans (Fintype.card_fin _)
  have hr₃ : finrank K (LinearMap.range f₃) = r₃ :=
    (finrank_eq_card_basis B₃).trans (Fintype.card_fin _)
  have hr₄ : finrank K (LinearMap.range f₄) = r₄ :=
    (finrank_eq_card_basis B₄).trans (Fintype.card_fin _)
  have ha₆ : finrank K A₆ = a₆ := (finrank_eq_card_basis b₆).trans (Fintype.card_fin _)
  -- Bases of `A₂`, …, `A₅` adapted to the sequence: `c₂ = (f₁ ∘ b₁, v)`, `c₃ = (f₂ ∘ v, w)`,
  -- `c₄ = (f₃ ∘ w, x)` and `c₅ = (f₄ ∘ x, y)`, with `f₅ ∘ y = b₆`.
  obtain ⟨v, c₂, hv, hc₂⟩ := Basis.exists_coe_eq_append_lift hf₁ h₁₂.rangeRestrict
    f₂.surjective_rangeRestrict b₁ B₂
  obtain ⟨w, c₃, hw, hc₃⟩ := Basis.exists_coe_eq_append_lift
    (LinearMap.range f₂).injective_subtype h₂₃.range_subtype.rangeRestrict
    f₃.surjective_rangeRestrict B₂ B₃
  obtain ⟨x, c₄, hx, hc₄⟩ := Basis.exists_coe_eq_append_lift
    (LinearMap.range f₃).injective_subtype h₃₄.range_subtype.rangeRestrict
    f₄.surjective_rangeRestrict B₃ B₄
  obtain ⟨y, c₅, hy, hc₅⟩ := Basis.exists_coe_eq_append_lift
    (LinearMap.range f₄).injective_subtype h₄₅.range_subtype hf₅ B₄ b₆
  rw [← hv, LinearMap.subtype_comp_rangeRestrict_comp] at hc₃
  rw [← hw, LinearMap.subtype_comp_rangeRestrict_comp] at hc₄
  rw [← hx, LinearMap.subtype_comp_rangeRestrict_comp] at hc₅
  have e₂ : finrank K A₂ = a₁ + r₂ := (finrank_eq_card_basis c₂).trans (Fintype.card_fin _)
  have e₃ : finrank K A₃ = r₂ + r₃ := (finrank_eq_card_basis c₃).trans (Fintype.card_fin _)
  have e₄ : finrank K A₄ = r₃ + r₄ := (finrank_eq_card_basis c₄).trans (Fintype.card_fin _)
  have e₅ : finrank K A₅ = r₄ + a₆ := (finrank_eq_card_basis c₅).trans (Fintype.card_fin _)
  -- The sign, in terms of the dimensions `a₁`, `a₁ + r₂`, `r₂ + r₃`, `r₃ + r₄`, `r₄ + a₆`, `a₆`.
  have hsign : (-1 : K) ^ ((finrank K A₁ + finrank K A₂) * (finrank K A₂ + finrank K A₃) +
      (finrank K A₄ + finrank K A₅) * (finrank K A₅ + finrank K A₆)) =
      (-1) ^ (a₁ * r₂ + r₂ * r₃ + r₃ * r₄ + r₄ * a₆) := by
    rw [ha₁, e₂, e₃, e₄, e₅, ha₆, show (a₁ + (a₁ + r₂)) * (a₁ + r₂ + (r₂ + r₃)) +
        (r₃ + r₄ + (r₄ + a₆)) * (r₄ + a₆ + a₆) = a₁ * r₂ + r₂ * r₃ + r₃ * r₄ + r₄ * a₆ +
        2 * (a₁ * a₁ + 2 * a₁ * r₂ + a₁ * r₃ + r₂ * r₂ + r₃ * a₆ + r₄ * r₄ + 2 * r₄ * a₆ +
          a₆ * a₆) by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign]
  exact detLineSixTermEquiv_detLineDualTMulDualEquiv_of_basis hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅ ha₁ hr₂ hr₃
    hr₄ ha₆ b₁ b₆ c₂ hc₂ c₃ hc₃ c₄ hc₄ c₅ hc₅ hy z

section Congr

variable {B₁ B₂ B₃ B₄ B₅ B₆ : Type*} [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂]
  [Module K B₂] [AddCommGroup B₃] [Module K B₃] [AddCommGroup B₄] [Module K B₄]
  [AddCommGroup B₅] [Module K B₅] [AddCommGroup B₆] [Module K B₆]
  {g₁ : B₁ →ₗ[K] B₂} {g₂ : B₂ →ₗ[K] B₃} {g₃ : B₃ →ₗ[K] B₄} {g₄ : B₄ →ₗ[K] B₅}
  {g₅ : B₅ →ₗ[K] B₆} [FiniteDimensional K B₁] [FiniteDimensional K B₃] [FiniteDimensional K B₅]
  (hg₁ : Function.Injective g₁) (k₁₂ : Function.Exact g₁ g₂) (k₂₃ : Function.Exact g₂ g₃)
  (k₃₄ : Function.Exact g₃ g₄) (k₄₅ : Function.Exact g₄ g₅) (hg₅ : Function.Surjective g₅)

include hg₁ k₁₂ k₂₃ k₃₄ k₄₅ hg₅ in
/-- **The six-term isomorphism of a sequence isomorphic to the dual sequence.** Let
`0 → B₁ → ⋯ → B₆ → 0` be an exact sequence identified with the dual sequence
`0 → A₆^* → ⋯ → A₁^* → 0` by isomorphisms `eᵢ : Bᵢ ≃ A₇₋ᵢ^*` commuting with the maps. Then the
six-term isomorphism of `A`, applied to the transport of `z ∈ det B₂ ⊗ (det B₅)^*` to
`det A₂ ⊗ (det A₅)^*` (along `e₂`, `e₅` and `TauCeti.detLineDualTMulDualEquiv`), is the six-term
isomorphism of `B` followed by the same transports, up to the sign of
`TauCeti.detLineSixTermEquiv_detLineDualTMulDualEquiv`. -/
theorem detLineSixTermEquiv_detLineDualTMulDualEquiv_congr (e₁ : B₁ ≃ₗ[K] Dual K A₆)
    (e₂ : B₂ ≃ₗ[K] Dual K A₅) (e₃ : B₃ ≃ₗ[K] Dual K A₄) (e₄ : B₄ ≃ₗ[K] Dual K A₃)
    (e₅ : B₅ ≃ₗ[K] Dual K A₂) (e₆ : B₆ ≃ₗ[K] Dual K A₁)
    (c₁ : f₅.dualMap ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ g₁)
    (c₂ : f₄.dualMap ∘ₗ e₂.toLinearMap = e₃.toLinearMap ∘ₗ g₂)
    (c₃ : f₃.dualMap ∘ₗ e₃.toLinearMap = e₄.toLinearMap ∘ₗ g₃)
    (c₄ : f₂.dualMap ∘ₗ e₄.toLinearMap = e₅.toLinearMap ∘ₗ g₄)
    (c₅ : f₁.dualMap ∘ₗ e₅.toLinearMap = e₆.toLinearMap ∘ₗ g₅)
    (z : detLine K B₂ ⊗[K] Dual K (detLine K B₅)) :
    detLineSixTermEquiv hf₁ h₁₂ h₂₃ h₃₄ h₄₅ hf₅ (detLineDualTMulDualEquiv K A₂ A₅
        (TensorProduct.congr e₂.detLineCongr e₅.detLineCongr.symm.dualMap z)) =
      (-1 : K) ^ ((finrank K A₁ + finrank K A₂) * (finrank K A₂ + finrank K A₃) +
          (finrank K A₄ + finrank K A₅) * (finrank K A₅ + finrank K A₆)) •
        TensorProduct.comm K _ _ (TensorProduct.congr
          (TensorProduct.congr e₁.detLineCongr e₄.detLineCongr.symm.dualMap ≪≫ₗ
            detLineDualTMulDualEquiv K A₃ A₆)
          (TensorProduct.congr e₃.detLineCongr e₆.detLineCongr.symm.dualMap ≪≫ₗ
            detLineDualTMulDualEquiv K A₁ A₄)
          (detLineSixTermEquiv hg₁ k₁₂ k₂₃ k₃₄ k₄₅ hg₅ z)) := by
  rw [detLineSixTermEquiv_detLineDualTMulDualEquiv, detLineSixTermEquiv_congr hg₁ k₁₂ k₂₃ k₃₄ k₄₅
    hg₅ (LinearMap.dualMap_injective_of_surjective hf₅) h₄₅.dualMap h₃₄.dualMap h₂₃.dualMap
    h₁₂.dualMap (LinearMap.dualMap_surjective_of_injective hf₁) e₁ e₂ e₃ e₄ e₅ e₆ c₁ c₂ c₃ c₄ c₅,
    TensorProduct.congr_trans, LinearEquiv.trans_apply]

end Congr

end SixTerm

end TauCeti
