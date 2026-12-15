/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
-- Non-public, used only in the proofs: lifting an invertible matrix along an injective ring map,
-- and the composition, inversion and base change of the similitude identity `γ J γᵀ = c • J`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# The paramodular level subgroup `K(t)` of the symplectic similitude group

Let `R` be a commutative ring with an algebra map to a commutative ring `K` (in practice a field
containing `R`, such as `ℚ_x ⊇ ℤ_x`), `t ∈ R`, and `i ∈ l`. The
**paramodular lattice** `L_t ⊆ K^(l ⊕ l)` (`TauCeti.GSp.paramodularLattice`) is the `R`-submodule
of the vectors whose coordinates lie in `R`, the `inr i`-th one in `tR`:

```text
L_t = R ⊕ ⋯ ⊕ R ⊕ tR ⊕ R ⊕ ⋯ ⊕ R        (tR in the place inr i).
```

The **paramodular level subgroup** `K(t) ⊆ GSp(l ⊕ l, K)` (`TauCeti.GSp.paramodularLevel`) is the
stabiliser of `L_t` among the similitudes whose multiplier is (the image of) a unit of `R`. For a
prime `x`, `R = ℤ_x`, `K = ℚ_x`, `t = xⁿ` and `l = Fin 2` this is the local paramodular group
`K(xⁿ)` of `GSp₄(ℚ_x)`; for `R = ℤ`, `K = ℚ` and `t = N`, its elements of multiplier `1` form the
global paramodular group of level `N`, the stabiliser in `Sp₄(ℚ)` of `ℤ ⊕ ℤ ⊕ ℤ ⊕ Nℤ`. In
modularity lifting for `GSp₄` at minimal level, the paramodular group of level `x` is the local
level at a prime `x` where the residual representation has unipotent monodromy of rank one.

Entrywise (`TauCeti.GSp.mem_paramodularLevel_iff_apply_mem`), `γ ∈ K(t)` exactly when its
multiplier is a unit of `R` and, writing `R` for the image of `R` in `K`,

* every entry except `γ_{inl i, inr i}` lies in `R`, and `t γ_{inl i, inr i} ∈ R`;
* the `inr i`-th row and the `inl i`-th column lie in `tR` off the diagonal.

For `l = Fin 2` and `i = 1`, the coordinates being ordered `inl 0, inl 1, inr 0, inr 1`, this is
the familiar shape

```text
⎛ R   tR  R   R    ⎞
⎜ R   R   R   t⁻¹R ⎟
⎜ R   tR  R   R    ⎟
⎝ tR  tR  tR  R    ⎠.
```

The column condition is stability of `L_t`; the row condition is stability of the dual lattice of
`L_t` for the standard alternating form, which follows because a similitude with unit multiplier
carries dual lattices to dual lattices. The proof reads it off the inverse `γ⁻¹ = -c⁻¹ J γᵀ J`.

Two comparisons with the integral group `GSp(l ⊕ l, R)`, along an injective `algebraMap`:

* The paramodular group meets `GSp(l ⊕ l, R)` in the similitudes whose `inr i`-th row and `inl i`-th
  column are divisible by `t` off the diagonal (`TauCeti.GSp.map_mem_paramodularLevel_iff`). When
  `t` generates the kernel of a map `f : R →+* k` to a field, this is the Klingen level `Π(f)`
  (`TauCeti.GSp.comap_paramodularLevel_eq_klingenLevel`): the row condition follows from the column
  condition because the Klingen parabolic stabilises the orthogonal hyperplane
  (`TauCeti.GSp.apply_inr_eq_zero_of_mem_klingenParabolic`). So `K(x) ∩ GSp₄(ℤ_x)` is the Klingen
  parahoric `Π(x)`.
* For a unit `t`, `K(t)` is `GSp(l ⊕ l, R)` itself
  (`TauCeti.GSp.paramodularLevel_eq_range_map_of_isUnit`). Conversely, if `t` becomes a unit in
  `K` (for a field `K`, if `t ≠ 0`), the group `K(t)` is contained in `GSp(l ⊕ l, R)` only when
  `t` is a unit of `R` (`TauCeti.GSp.paramodularLevel_le_range_map_iff`): otherwise the Siegel
  unipotent element with entry `t⁻¹` in place `(inl i, inr i)` lies in `K(t)` but not in
  `GSp(l ⊕ l, R)`.

## Main definitions

* `TauCeti.GSp.paramodularLattice`: the lattice `L_t`.
* `TauCeti.GSp.paramodularLevel`: the paramodular level subgroup `K(t)`.

## Main results

* `TauCeti.GSp.mem_paramodularLattice_iff`, `TauCeti.GSp.mem_paramodularLevel_iff`: membership.
* `TauCeti.GSp.mem_paramodularLevel_iff_apply_mem`: the entrywise description of `K(t)`.
* `TauCeti.GSp.map_mem_paramodularLevel_iff`: `K(t) ∩ GSp(l ⊕ l, R)` by divisibility of entries.
* `TauCeti.GSp.comap_paramodularLevel_eq_klingenLevel`: `K(t) ∩ GSp(l ⊕ l, R) = Π(f)` when
  `ker f = (t)`.
* `TauCeti.GSp.paramodularLevel_eq_range_map_of_isUnit`,
  `TauCeti.GSp.paramodularLevel_le_range_map_iff`: `K(t) = GSp(l ⊕ l, R)` for a unit `t`, and
  `K(t) ⊆ GSp(l ⊕ l, R)` only then.

## References

* B. Roberts and R. Schmidt, *Local newforms for GSp(4)*, Lecture Notes in Math. 1918, Springer
  (2007): the paramodular groups `K(𝔭ⁿ)` of `GSp₄` over a nonarchimedean local field.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020); arXiv:1907.08691, §§5.1–5.2: the paramodular level
  at the auxiliary primes of type `U₁` in the minimal tame level.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

variable {l : Type*} [DecidableEq l] [Fintype l]
variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

/-! ### The paramodular lattice -/

/-- The **paramodular lattice** `L_t = R ⊕ ⋯ ⊕ tR ⊕ ⋯ ⊕ R` of `K^(l ⊕ l)`: the vectors whose
coordinates lie in (the image of) `R`, the `inr i`-th one in `tR`. -/
def paramodularLattice (t : R) (i : l) : Submodule R (l ⊕ l → K) :=
  Submodule.pi Set.univ fun k ↦
    R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) k

variable {K}

omit [Fintype l] in
/-- **Membership in `L_t`**: the coordinates lie in `R`, the `inr i`-th one in `tR`. -/
@[simp]
theorem mem_paramodularLattice_iff {t : R} {i : l} {v : l ⊕ l → K} :
    v ∈ paramodularLattice K t i ↔
      (∀ k, k ≠ Sum.inr i → v k ∈ (algebraMap R K).range) ∧
        v (Sum.inr i) ∈ R ∙ algebraMap R K t := by
  simp only [paramodularLattice, Submodule.mem_pi, Set.mem_univ, true_imp_iff]
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, by simpa using h (Sum.inr i)⟩, fun ⟨h, hi⟩ k ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h k)
    exact ⟨r, by simpa [Pi.mulSingle_eq_of_ne hk, Algebra.smul_def] using hr⟩
  · by_cases hk : k = Sum.inr i
    · subst hk
      simpa using hi
    · obtain ⟨r, hr⟩ := h k hk
      exact Submodule.mem_span_singleton.2 ⟨r, by simp [Pi.mulSingle_eq_of_ne hk,
        Algebra.smul_def, hr]⟩

/-- **Stability of `L_t` under a matrix, entrywise**: writing `d` for the coordinate weights of
`L_t` (`t` at `inr i`, `1` elsewhere), `A L_t ⊆ L_t` exactly when `d_b A_{ab} ∈ R d_a`. -/
private theorem forall_mulVec_mem_paramodularLattice_iff {t : R} {i : l}
    (A : Matrix (l ⊕ l) (l ⊕ l) K) :
    (∀ v ∈ paramodularLattice K t i, A *ᵥ v ∈ paramodularLattice K t i) ↔
      ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b * A a b ∈
        R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a := by
  set d : l ⊕ l → K := Pi.mulSingle (Sum.inr i) (algebraMap R K t)
  have hL (v : l ⊕ l → K) : v ∈ paramodularLattice K t i ↔ ∀ k, v k ∈ R ∙ d k := by
    simp [paramodularLattice, Submodule.mem_pi, d]
  simp only [hL]
  refine ⟨fun h a b ↦ ?_, fun h v hv a ↦ ?_⟩
  · -- Test on the generator `d_b e_b` of `L_t`.
    have hv : ∀ k, (Pi.single b (d b) : l ⊕ l → K) k ∈ R ∙ d k := by
      intro k
      by_cases hk : k = b
      · subst hk
        simp
      · simp [Pi.single_eq_of_ne hk]
    simpa [mul_comm] using h _ hv a
  · choose r hr using fun k ↦ Submodule.mem_span_singleton.1 (hv k)
    rw [Matrix.mulVec, dotProduct]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← hr k, mul_smul_comm, mul_comm]
    exact Submodule.smul_mem _ _ (h a k)

/-! ### The paramodular level subgroup -/

variable (K) in
/-- The **paramodular level subgroup** `K(t)` of `GSp(l ⊕ l, K)`: the similitudes `γ` whose
multiplier is (the image of) a unit of `R` and which stabilise the paramodular lattice,
`γ L_t = L_t`. For `R = ℤ_x`, `K = ℚ_x`, `t = xⁿ` and `l = Fin 2` this is the local paramodular
group `K(xⁿ)` of `GSp₄(ℚ_x)`. -/
def paramodularLevel (t : R) (i : l) : Subgroup (GSp l K) where
  carrier := {γ | (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      ∀ v, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) *ᵥ v ∈ paramodularLattice K t i ↔
        v ∈ paramodularLattice K t i}
  mul_mem' := by
    rintro γ δ ⟨⟨u, hu⟩, hγ⟩ ⟨⟨w, hw⟩, hδ⟩
    refine ⟨⟨u * w, ?_⟩, fun v ↦ ?_⟩
    · simpa [map_mul] using mul_mul_J_mul_transpose_eq_mul_smul hu hw
    · simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hγ, hδ]
  one_mem' := ⟨⟨1, by simp⟩, fun v ↦ by simp⟩
  inv_mem' := by
    rintro γ ⟨⟨u, hu⟩, hγ⟩
    refine ⟨⟨u⁻¹, ?_⟩, fun v ↦ ?_⟩
    · simpa using mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one
        (c := Units.map (algebraMap R K : R →* K) u) (Units.inv_mul (γ : GL (l ⊕ l) K)) hu
    · rw [← hγ, Matrix.mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, Matrix.one_mulVec]

/-- **Membership in `K(t)`**: the multiplier is a unit of `R`, and `γ L_t = L_t`, that is,
`γ v ∈ L_t ↔ v ∈ L_t` for every vector `v`. -/
theorem mem_paramodularLevel_iff {t : R} {i : l} {γ : GSp l K} :
    γ ∈ paramodularLevel K t i ↔
      (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      ∀ v, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) *ᵥ v ∈ paramodularLattice K t i ↔
        v ∈ paramodularLattice K t i :=
  Iff.rfl

/-! ### The entrywise description -/

/-- An entry of `J Aᵀ J` is, up to sign, the entry of `A` at the transposed position with both
indices swapped between the two summands of `l ⊕ l`. -/
private theorem mul_J_mul_transpose_mul_J_apply_mem (S : Submodule R K)
    (A : Matrix (l ⊕ l) (l ⊕ l) K) {a b : l ⊕ l} (c : K)
    (h : c * A (Sum.swap b) (Sum.swap a) ∈ S) : c * (J l K * Aᵀ * J l K) a b ∈ S := by
  rcases a with x | x <;> rcases b with y | y <;>
    simpa [Matrix.mul_apply, J, Fintype.sum_sum_type, Matrix.one_apply] using h

/-- The entries of the inverse of a similitude whose multiplier is a unit of `R`: since
`γ⁻¹ = -c⁻¹ J γᵀ J`, the entry `γ⁻¹_{ab}` lies in every `R`-submodule containing
`γ_{swap b, swap a}`. -/
private theorem mul_inv_apply_mem {γ : GSp l K} {u : Rˣ}
    (hu : ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K)
    (S : Submodule R K) {a b : l ⊕ l} (c : K)
    (h : c * ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.swap b) (Sum.swap a) ∈ S) :
    c * ((γ⁻¹ : GSp l K) : GL (l ⊕ l) K).val a b ∈ S := by
  have hinv : ((γ⁻¹ : GSp l K) : GL (l ⊕ l) K).val = -algebraMap R K ↑u⁻¹ •
      (J l K * ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ * J l K) := by
    rw [Subgroup.coe_inv, Matrix.coe_units_inv]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.smul_mul, J_squared,
      smul_smul, neg_mul, ← map_mul, Units.inv_mul, map_one]
    simp
  rw [hinv, Matrix.smul_apply, smul_eq_mul, mul_left_comm, neg_mul, neg_mem_iff,
    ← Algebra.smul_def]
  exact S.smul_mem _ (mul_J_mul_transpose_mul_J_apply_mem S _ c h)

/-- `K(t)` through two lattice conditions on `γ`: stability of `L_t` (with weights `d`), and
stability of its dual lattice (with weights `d ∘ swap`), which is the stability of `L_t` under
`γ⁻¹`. -/
private theorem mem_paramodularLevel_iff_weights {t : R} {i : l} {γ : GSp l K} :
    γ ∈ paramodularLevel K t i ↔
      (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      (∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b *
          ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈
        R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a) ∧
      ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap a) *
          ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈
        R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap b) := by
  refine ⟨fun ⟨⟨u, hu⟩, hγ⟩ ↦ ⟨⟨u, hu⟩,
    (forall_mulVec_mem_paramodularLattice_iff _).1 fun v hv ↦ (hγ v).2 hv, fun a b ↦ ?_⟩,
    fun ⟨⟨u, hu⟩, hα, hβ⟩ ↦ ⟨⟨u, hu⟩, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦
      (forall_mulVec_mem_paramodularLattice_iff _).2 hα v hv⟩⟩⟩
  · -- `γ⁻¹` stabilises `L_t`, and `γ = (γ⁻¹)⁻¹`.
    have hinv : ∀ v ∈ paramodularLattice K t i,
        ((γ⁻¹ : GSp l K) : GL (l ⊕ l) K).val *ᵥ v ∈ paramodularLattice K t i := fun v hv ↦
      (hγ _).1 (by rwa [Matrix.mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv,
        Matrix.one_mulVec])
    have hu' : (((γ⁻¹ : GSp l K) : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        (((γ⁻¹ : GSp l K) : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ =
          algebraMap R K ↑u⁻¹ • J l K := by
      simpa using mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one
        (c := Units.map (algebraMap R K : R →* K) u) (Units.inv_mul (γ : GL (l ⊕ l) K)) hu
    simpa using mul_inv_apply_mem hu' _ _
      ((forall_mulVec_mem_paramodularLattice_iff _).1 hinv (Sum.swap b) (Sum.swap a))
  · -- The dual condition on `γ` says that `γ⁻¹` stabilises `L_t`, and `v = γ⁻¹ (γ v)`.
    have hinv : ∀ v ∈ paramodularLattice K t i,
        ((γ⁻¹ : GSp l K) : GL (l ⊕ l) K).val *ᵥ v ∈ paramodularLattice K t i :=
      (forall_mulVec_mem_paramodularLattice_iff _).2 fun a b ↦ mul_inv_apply_mem hu _ _ (by
        simpa using hβ (Sum.swap b) (Sum.swap a))
    simpa [Matrix.mulVec_mulVec, Subgroup.coe_inv] using hinv _ hv

omit [Fintype l] [DecidableEq l] in
/-- `x ∈ R ∙ 1` exactly when `x` lies in the image of `R`. -/
private theorem mem_span_one_iff {x : K} : x ∈ R ∙ (1 : K) ↔ x ∈ (algebraMap R K).range := by
  rw [← Submodule.one_eq_span, Submodule.mem_one, RingHom.mem_range]

omit [Fintype l] [DecidableEq l] in
/-- A multiple of `t` lies in the image of `R`. -/
private theorem mem_range_of_mem_span_algebraMap {t : R} {x : K}
    (hx : x ∈ R ∙ algebraMap R K t) : x ∈ (algebraMap R K).range := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨r * t, by simp [Algebra.smul_def]⟩

omit [Fintype l] [DecidableEq l] in
/-- `t` times an element of the image of `R` is a multiple of `t`. -/
private theorem algebraMap_mul_mem_span {t : R} {x : K} (hx : x ∈ (algebraMap R K).range) :
    algebraMap R K t * x ∈ R ∙ algebraMap R K t := by
  obtain ⟨r, rfl⟩ := hx
  exact Submodule.mem_span_singleton.2 ⟨r, by simp [Algebra.smul_def, mul_comm]⟩

omit [Fintype l] in
/-- The two weighted lattice conditions give the entrywise shape of `K(t)`. -/
private theorem apply_mem_of_forall_mul_mem {t : R} {i : l} {A : Matrix (l ⊕ l) (l ⊕ l) K}
    (hα : ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b * A a b ∈
      R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a)
    (hβ : ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap a) * A a b ∈
      R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap b)) :
    (∀ a b, a ≠ Sum.inl i ∨ b ≠ Sum.inr i → A a b ∈ (algebraMap R K).range) ∧
      (∀ b, b ≠ Sum.inr i → A (Sum.inr i) b ∈ R ∙ algebraMap R K t) ∧
      (∀ a, a ≠ Sum.inl i → A a (Sum.inl i) ∈ R ∙ algebraMap R K t) ∧
      algebraMap R K t * A (Sum.inl i) (Sum.inr i) ∈ (algebraMap R K).range := by
  have hswap {a : l ⊕ l} (ha : a ≠ Sum.inl i) : Sum.swap a ≠ Sum.inr i := by
    rwa [ne_eq, ← Sum.swap_inj, Sum.swap_swap, Sum.swap_inr]
  refine ⟨fun a b hab ↦ ?_, fun b hb ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · by_cases hb : b = Sum.inr i
    · subst hb
      have ha : a ≠ Sum.inl i := hab.resolve_right (not_not.2 rfl)
      simpa [Pi.mulSingle_eq_of_ne (hswap ha), mem_span_one_iff] using hβ a (Sum.inr i)
    · by_cases ha : a = Sum.inr i
      · subst ha
        exact mem_range_of_mem_span_algebraMap
          (by simpa [Pi.mulSingle_eq_of_ne hb] using hα (Sum.inr i) b)
      · simpa [Pi.mulSingle_eq_of_ne hb, Pi.mulSingle_eq_of_ne ha, mem_span_one_iff] using hα a b
  · simpa [Pi.mulSingle_eq_of_ne hb] using hα (Sum.inr i) b
  · simpa [Pi.mulSingle_eq_of_ne (hswap ha)] using hβ a (Sum.inl i)
  · simpa [mem_span_one_iff] using hα (Sum.inl i) (Sum.inr i)

omit [Fintype l] in
/-- The entrywise shape of `K(t)` gives the two weighted lattice conditions. -/
private theorem forall_mul_mem_of_apply_mem {t : R} {i : l} {A : Matrix (l ⊕ l) (l ⊕ l) K}
    (hint : ∀ a b, a ≠ Sum.inl i ∨ b ≠ Sum.inr i → A a b ∈ (algebraMap R K).range)
    (hrow : ∀ b, b ≠ Sum.inr i → A (Sum.inr i) b ∈ R ∙ algebraMap R K t)
    (hcol : ∀ a, a ≠ Sum.inl i → A a (Sum.inl i) ∈ R ∙ algebraMap R K t)
    (hcorner : algebraMap R K t * A (Sum.inl i) (Sum.inr i) ∈ (algebraMap R K).range) :
    (∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b * A a b ∈
      R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a) ∧
    ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap a) * A a b ∈
      R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap b) := by
  have hswap {a : l ⊕ l} (ha : a ≠ Sum.inl i) : Sum.swap a ≠ Sum.inr i := by
    rwa [ne_eq, ← Sum.swap_inj, Sum.swap_swap, Sum.swap_inr]
  have hrT {x : K} (hx : x ∈ (algebraMap R K).range) :
      algebraMap R K t * x ∈ (algebraMap R K).range :=
    mem_range_of_mem_span_algebraMap (algebraMap_mul_mem_span hx)
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · by_cases hb : b = Sum.inr i
    · subst hb
      by_cases ha : a = Sum.inr i
      · subst ha
        simpa using algebraMap_mul_mem_span (hint _ _ (Or.inl Sum.inr_ne_inl))
      · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne ha, mem_span_one_iff]
        by_cases ha' : a = Sum.inl i
        · subst ha'
          exact hcorner
        · exact hrT (hint _ _ (Or.inl ha'))
    · rw [Pi.mulSingle_eq_of_ne hb, one_mul]
      by_cases ha : a = Sum.inr i
      · subst ha
        simpa using hrow b hb
      · rw [Pi.mulSingle_eq_of_ne ha, mem_span_one_iff]
        exact hint _ _ (Or.inr hb)
  · by_cases ha : a = Sum.inl i
    · subst ha
      rw [Sum.swap_inl, Pi.mulSingle_eq_same]
      by_cases hb : b = Sum.inl i
      · subst hb
        simpa using algebraMap_mul_mem_span (hint _ _ (Or.inr Sum.inl_ne_inr))
      · rw [Pi.mulSingle_eq_of_ne (hswap hb), mem_span_one_iff]
        by_cases hb' : b = Sum.inr i
        · subst hb'
          exact hcorner
        · exact hrT (hint _ _ (Or.inr hb'))
    · rw [Pi.mulSingle_eq_of_ne (hswap ha), one_mul]
      by_cases hb : b = Sum.inl i
      · subst hb
        simpa using hcol a ha
      · rw [Pi.mulSingle_eq_of_ne (hswap hb), mem_span_one_iff]
        exact hint _ _ (Or.inl ha)

/-- **The entrywise description of `K(t)`**: a similitude `γ` lies in `K(t)` exactly when its
multiplier is a unit of `R`, every entry other than `γ_{inl i, inr i}` lies in `R`, the
`inr i`-th row and the `inl i`-th column lie in `tR` off the diagonal, and
`t γ_{inl i, inr i} ∈ R`. -/
theorem mem_paramodularLevel_iff_apply_mem {t : R} {i : l} {γ : GSp l K} :
    γ ∈ paramodularLevel K t i ↔
      (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      (∀ a b, a ≠ Sum.inl i ∨ b ≠ Sum.inr i →
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈ (algebraMap R K).range) ∧
      (∀ b, b ≠ Sum.inr i →
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inr i) b ∈ R ∙ algebraMap R K t) ∧
      (∀ a, a ≠ Sum.inl i →
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a (Sum.inl i) ∈ R ∙ algebraMap R K t) ∧
      algebraMap R K t * ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inr i) ∈
        (algebraMap R K).range := by
  rw [mem_paramodularLevel_iff_weights]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hα, hβ⟩ ↦ apply_mem_of_forall_mul_mem hα hβ,
    fun ⟨hint, hrow, hcol, hcorner⟩ ↦ forall_mul_mem_of_apply_mem hint hrow hcol hcorner⟩

/-! ### Comparison with the integral similitudes -/

/-- Along an injective `algebraMap`, `algebraMap x ∈ R ∙ algebraMap t` is divisibility `t ∣ x`. -/
private theorem algebraMap_mem_span_singleton_iff (hinj : Function.Injective (algebraMap R K))
    {t x : R} : algebraMap R K x ∈ R ∙ algebraMap R K t ↔ t ∣ x := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, hinj ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
  · rw [← hr, Algebra.smul_def, ← map_mul, mul_comm]
  · rw [hr, Algebra.smul_def, ← map_mul, mul_comm]

/-- **`K(t) ∩ GSp(l ⊕ l, R)`**: along an injective `algebraMap`, an integral similitude lies in
`K(t)` exactly when its `inr i`-th row and its `inl i`-th column are divisible by `t` off the
diagonal. -/
theorem map_mem_paramodularLevel_iff (hinj : Function.Injective (algebraMap R K)) {t : R} {i : l}
    {δ : GSp l R} :
    map l (algebraMap R K) δ ∈ paramodularLevel K t i ↔
      (∀ b, b ≠ Sum.inr i → t ∣ ((δ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inr i) b) ∧
        ∀ a, a ≠ Sum.inl i → t ∣ ((δ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) a (Sum.inl i) := by
  obtain ⟨c, hc⟩ := mem_iff.1 δ.property
  simp only [mem_paramodularLevel_iff_apply_mem, coe_map, Matrix.GeneralLinearGroup.map_apply,
    algebraMap_mem_span_singleton_iff hinj, RingHom.mem_range, exists_apply_eq_apply,
    implies_true, true_and, ← map_mul]
  rw [and_true, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨c, map_mul_J_mul_transpose_map_eq_smul (algebraMap R K) hc⟩

/-- **The paramodular group meets `GSp(l ⊕ l, R)` in the Klingen level**: if `t` generates the
kernel of `f : R →+* k` to a field, then `K(t) ∩ GSp(l ⊕ l, R) = Π(f)`. For a prime `x` this is
`K(x) ∩ GSp₄(ℤ_x) = Π(x)`. -/
theorem comap_paramodularLevel_eq_klingenLevel (hinj : Function.Injective (algebraMap R K))
    {k : Type*} [Field k] {f : R →+* k} {t : R} (hf : RingHom.ker f = Ideal.span {t}) (i : l) :
    (paramodularLevel K t i).comap (map l (algebraMap R K)) = klingenLevel l f i := by
  have hdvd (x : R) : t ∣ x ↔ f x = 0 := by
    rw [← RingHom.mem_ker, hf, Ideal.mem_span_singleton]
  ext δ
  rw [Subgroup.mem_comap, map_mem_paramodularLevel_iff hinj, mem_klingenLevel_iff]
  simp only [hdvd]
  -- The row condition follows from the column condition by the symplectic relations.
  refine ⟨And.right, fun h ↦ ⟨fun b hb ↦ ?_, h⟩⟩
  simpa using apply_inr_eq_zero_of_mem_klingenParabolic
    (mem_klingenLevel_iff_map_mem.1 (mem_klingenLevel_iff.2 h)) hb

/-- **At unit level `K(t)` is the integral similitude group**: for a unit `t`, along an injective
`algebraMap`, `K(t) = GSp(l ⊕ l, R)`. -/
theorem paramodularLevel_eq_range_map_of_isUnit (hinj : Function.Injective (algebraMap R K))
    {t : R} (ht : IsUnit t) (i : l) :
    paramodularLevel K t i = (map l (algebraMap R K)).range := by
  refine le_antisymm (fun γ hγ ↦ ?_) ?_
  · -- The entries of an element of `K(t)` lie in `R`, the corner one because `t` is a unit.
    have hint {δ : GSp l K} (hδ : δ ∈ paramodularLevel K t i) (a b : l ⊕ l) :
        ((δ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈ (algebraMap R K).range := by
      obtain ⟨-, hint, -, -, hcorner⟩ := mem_paramodularLevel_iff_apply_mem.1 hδ
      by_cases hab : a = Sum.inl i ∧ b = Sum.inr i
      · obtain ⟨rfl, rfl⟩ := hab
        obtain ⟨r, hr⟩ := hcorner
        refine ⟨↑ht.unit⁻¹ * r, ?_⟩
        rw [map_mul, hr, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]
      · exact hint a b (not_and_or.1 hab)
    obtain ⟨A, hA⟩ := (Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective hinj).2
      ⟨hint hγ, hint (inv_mem hγ)⟩
    have hAmem : A ∈ GSp l R := by
      rw [← map_mem_iff hinj, hA]
      exact γ.property
    exact ⟨⟨A, hAmem⟩, Subtype.ext (by rw [coe_map]; exact hA)⟩
  · rintro _ ⟨δ, rfl⟩
    rw [map_mem_paramodularLevel_iff hinj]
    exact ⟨fun _ _ ↦ ht.dvd, fun _ _ ↦ ht.dvd⟩

/-- The Siegel unipotent element `(1 B; 0 1)`, with `B` the diagonal matrix with single nonzero
entry `s` in place `(i, i)`, lies in `K(t)` when `t s ∈ R`. -/
private theorem exists_mem_paramodularLevel_apply_eq {t : R} {i : l} {s : K}
    (hs : algebraMap R K t * s ∈ (algebraMap R K).range) :
    ∃ γ ∈ paramodularLevel K t i,
      ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inr i) = s := by
  set U := GLSymplectic.upperUnipotent (diagonal (Pi.single i s)) (isSymm_diagonal _)
  refine ⟨⟨U, GLSymplectic_le_GSp l K U.property⟩, ?_, by simp [U]⟩
  rw [mem_paramodularLevel_iff_apply_mem]
  refine ⟨⟨1, by simpa using GLSymplectic.mem_iff.1 U.property⟩, fun a b hab ↦ ?_,
    fun b hb ↦ ?_, fun a ha ↦ ?_, by simpa [U] using hs⟩
  · rcases a with x | x <;> rcases b with y | y <;> rcases eq_or_ne x y with rfl | hxy <;>
      simp_all [U]
  · rcases b with y | y <;> simp_all [U, eq_comm]
  · rcases a with x | x <;> simp_all [U]

/-- **`K(t)` is integral only at unit level**: along an injective `algebraMap`, if `t` becomes a
unit in `K` (for a field `K`, if `t ≠ 0`), the paramodular group `K(t)` is contained in
`GSp(l ⊕ l, R)` exactly when `t` is a unit of `R`. Otherwise the Siegel unipotent element with
entry `t⁻¹` in place `(inl i, inr i)` lies in `K(t)` but not in `GSp(l ⊕ l, R)`. -/
theorem paramodularLevel_le_range_map_iff (hinj : Function.Injective (algebraMap R K)) {t : R}
    (ht : IsUnit (algebraMap R K t)) (i : l) :
    paramodularLevel K t i ≤ (map l (algebraMap R K)).range ↔ IsUnit t := by
  refine ⟨fun h ↦ ?_, fun h ↦ (paramodularLevel_eq_range_map_of_isUnit hinj h i).le⟩
  obtain ⟨γ, hγ, hγs⟩ := exists_mem_paramodularLevel_apply_eq (t := t) (i := i)
    (s := ((ht.unit⁻¹ : Kˣ) : K)) ⟨1, by rw [map_one, IsUnit.mul_val_inv]⟩
  obtain ⟨δ, rfl⟩ := h hγ
  refine .of_mul_eq_one (((δ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
    (Sum.inl i) (Sum.inr i)) (hinj ?_)
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply] at hγs
  rw [map_mul, hγs, IsUnit.mul_val_inv, map_one]

end GSp

end TauCeti
