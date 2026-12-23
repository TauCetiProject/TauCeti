/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Cochain
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import TauCeti.Algebra.Lie.AlternatingMap
public import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# The Chevalley–Eilenberg complex of a Lie algebra

Let `L` be a Lie algebra over a commutative ring `R` and `M` an `L`-module. The
Chevalley–Eilenberg cochains of degree `n` are the alternating maps `L [⋀^Fin n]→ₗ[R] M`, and the
differential `d R L M n` sends an `n`-cochain `ω` to the `(n + 1)`-cochain
`(d ω)(x₀, …, xₙ) = ∑ i, (-1)^i ⁅xᵢ, ω(x₀, …, x̂ᵢ, …, xₙ)⁆`
`  + ∑_{i < j} (-1)^(i + j) ω(⁅xᵢ, xⱼ⁆, x₀, …, x̂ᵢ, …, x̂ⱼ, …, xₙ)`
(`d_zero_apply`, `d_succ_apply`). This file constructs the differential in every degree and
proves `d ∘ d = 0` (`d_d`).

The differential is constructed one degree at a time from the interior products
`ω.curryLeft x` and the Lie derivatives `⁅x, ω⁆` of `AlternatingMap.instLieRingModule`, through
Cartan's formula `ι_x d ω = ⁅x, ω⁆ - d ι_x ω` (`curryLeft_d_zero`, `curryLeft_d_succ`). This
formula, together with `[L_x, ι_y] = ι_{[x, y]}`, shows that the differential commutes with the
Lie derivatives (`lie_d`), and then that it squares to zero, both by induction on the degree.
The explicit formula is then deduced from Cartan's formula.

The differentials assemble into a cochain complex of `R`-modules, whose cohomology is the Lie
algebra cohomology of `L` with coefficients in `M` in every degree. In degrees one and two, the
cochains are identified with Mathlib's low-degree cochains `oneCochain` and `twoCochain`, and
the differential with `d₀₁`, Mathlib's `d₁₂` and, after forgetting alternation, `d₂₃`.
In degree zero, `cohomologyZeroEquiv` identifies cohomology with `LieModule.maxTrivSubmodule`,
using `HomologicalComplex.homologyEquivOfIncomingDEqZero` and the comparison
`oneCochainEquiv_d_zero`.

## Main definitions

* `TauCeti.LieModule.Cohomology.d`: the Chevalley–Eilenberg differential in degree `n`.
* `TauCeti.LieModule.Cohomology.cochainComplex`: the Chevalley–Eilenberg cochain complex.
* `TauCeti.LieModule.Cohomology.cohomology`: Lie algebra cohomology in degree `n`.
* `TauCeti.LieModule.Cohomology.cocyclesMk`: a cochain with vanishing differential, as a cycle of
  the complex.
* `TauCeti.LieModule.Cohomology.oneCochainEquiv`, `TauCeti.LieModule.Cohomology.twoCochainEquiv`:
  the comparison with the low-degree cochains.

## Main results

* `TauCeti.LieModule.Cohomology.d_succ_apply`: the explicit formula for the differential.
* `TauCeti.LieModule.Cohomology.curryLeft_d_succ`: Cartan's formula.
* `TauCeti.LieModule.Cohomology.lie_d`: the differential is a map of `L`-modules, and more
  generally commutes with a Lie algebra acting on `L` by derivations.
* `TauCeti.LieModule.Cohomology.d_mem_maxTrivSubmodule`: the differential preserves the cochains
  invariant under a Lie algebra acting on `L` by derivations.
* `TauCeti.LieModule.Cohomology.d_d`: the differential squares to zero.
* `TauCeti.LieModule.Cohomology.compLinearMap_d_eq_compAlternatingMap_d`: naturality of the
  differential along a Lie algebra morphism and a compatible map of coefficients.
* `TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one`,
  `TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv`: the comparison with `d₁₂` and `d₂₃`.

## References

* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  §7.7.
-/

public section

open Fin AlternatingMap _root_.LieModule.Cohomology

namespace TauCeti.LieModule.Cohomology

variable (R : Type*) [CommRing R]
variable (L : Type*) [LieRing L] [LieAlgebra R L]
variable (M : Type*) [AddCommGroup M] [Module R M]

section Differential

variable [LieRingModule L M] [LieModule R L M]

/-- The Lie derivatives `x ↦ ⁅x, ω⁆` of a cochain, as a linear map. -/
private def lieFamily {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) : L →ₗ[R] L [⋀^Fin n]→ₗ[R] M :=
  (LieModule.toEnd R L (L [⋀^Fin n]→ₗ[R] M) : L →ₗ[R] Module.End R _).flip ω

private theorem lieFamily_apply {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) (x : L) :
    lieFamily R L M ω x = ⁅x, ω⁆ := (rfl)

/-- The differential with values in multilinear maps, defined by Cartan's formula
`ι_x d ω = ⁅x, ω⁆ - d ι_x ω` before alternation is known. -/
private def dAux :
    (n : ℕ) → (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M
  | 0 =>
    { toFun ω := (toMultilinearMapLM ∘ₗ lieFamily R L M ω).uncurryLeft
      map_add' ω ω' := by ext v; simp [lieFamily_apply]
      map_smul' c ω := by ext v; simp [lieFamily_apply] }
  | n + 1 =>
    { toFun ω := (toMultilinearMapLM ∘ₗ lieFamily R L M ω - dAux n ∘ₗ ω.curryLeft).uncurryLeft
      map_add' ω ω' := by ext v; simp [lieFamily_apply]; abel
      map_smul' c ω := by ext v; simp [lieFamily_apply, smul_sub] }

variable {R L M}

private theorem dAux_zero_apply (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    dAux R L M 0 ω v = ⁅v 0, ω⁆ (tail v) := by
  simp [dAux, lieFamily_apply]

private theorem dAux_succ_apply {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (v : Fin (n + 2) → L) :
    dAux R L M (n + 1) ω v = ⁅v 0, ω⁆ (tail v) - dAux R L M n (ω.curryLeft (v 0)) (tail v) := by
  simp [dAux, lieFamily_apply]

/-- The multilinear differential vanishes on tuples with two equal entries. -/
private theorem dAux_map_eq_zero_of_eq :
    ∀ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin (n + 1) → L) (i j : Fin (n + 1)),
      v i = v j → i ≠ j → dAux R L M n ω v = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ i j _ hij ↦ absurd (Fin.ext (by omega)) hij
  | succ n ih =>
    intro ω v i j hv hij
    -- By induction, `dAux R L M n` is alternating; assemble it into the alternating map `D`.
    let D : (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] M :=
      { toFun η := ⟨dAux R L M n η, ih η⟩
        map_add' η η' := by ext; simp
        map_smul' c η := by ext; simp }
    let g : L →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] M := lieFamily R L M ω - D ∘ₗ ω.curryLeft
    -- Cartan's formula for `D` at `x`, with `ι_x ι_x ω = 0`, shows that `g x` vanishes when its
    -- first argument is `x`.
    have hg : ∀ x, (g x).curryLeft x = 0 := by
      intro x
      ext w
      have hL : ⁅x, ω⁆ (Matrix.vecCons x w) = ⁅x, ω.curryLeft x⁆ w := by
        rw [← curryLeft_apply_apply, curryLeft_lie, lie_self, _root_.map_zero, sub_zero]
      have hD : D (ω.curryLeft x) (Matrix.vecCons x w) = ⁅x, ω.curryLeft x⁆ w := by
        cases n with
        | zero => exact dAux_zero_apply _ _
        | succ m =>
          -- `D` is `dAux R L M (m + 1)` with its alternation attached.
          change dAux R L M (m + 1) _ _ = _
          simp [dAux_succ_apply, Fin.tail_def]
      simp only [g, curryLeft_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        lieFamily_apply, sub_apply, hL, hD, sub_self, zero_apply]
    have h := (uncurryLeft g hg).map_eq_zero_of_eq v hv hij
    rwa [uncurryLeft_apply] at h

variable (R L M)

/-- The Chevalley–Eilenberg differential from `n`-cochains to `(n + 1)`-cochains of `L` with
coefficients in `M`. -/
def d (n : ℕ) : (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] M where
  toFun ω := ⟨dAux R L M n ω, dAux_map_eq_zero_of_eq n ω⟩
  map_add' ω ω' := by ext; simp
  map_smul' c ω := by ext; simp

variable {R L M}

private theorem d_apply_eq_dAux {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin (n + 1) → L) :
    d R L M n ω v = dAux R L M n ω v := (rfl)

/-- Cartan's formula in degree zero: the interior product of `d ω` is the Lie derivative. -/
@[simp]
theorem curryLeft_d_zero (ω : L [⋀^Fin 0]→ₗ[R] M) (x : L) :
    (d R L M 0 ω).curryLeft x = ⁅x, ω⁆ := by
  ext w
  simp [d_apply_eq_dAux, dAux_zero_apply]

/-- **Cartan's formula** `ι_x d ω = L_x ω - d ι_x ω`. -/
@[simp]
theorem curryLeft_d_succ {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) :
    (d R L M (n + 1) ω).curryLeft x = ⁅x, ω⁆ - d R L M n (ω.curryLeft x) := by
  ext w
  simp [d_apply_eq_dAux, dAux_succ_apply]

/-- The differential commutes with identifying `Fin n` with `Fin m` along an equality of
degrees. -/
@[simp]
theorem d_domDomCongr_finCongr {n m : ℕ} (h : n = m) (ω : L [⋀^Fin n]→ₗ[R] M) :
    d R L M m (ω.domDomCongr (finCongr h)) =
      (d R L M n ω).domDomCongr (finCongr (congrArg (· + 1) h)) := by
  subst h
  rfl

/-- The differential of a `0`-cochain, that is of an element `ω ![]` of `M`. -/
@[simp]
theorem d_zero_apply (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    d R L M 0 ω v = ⁅v 0, ω ![]⁆ := by
  simp [d_apply_eq_dAux, dAux_zero_apply, Subsingleton.elim (tail v) ![]]

/-- A Chevalley–Eilenberg `0`-cochain has zero differential exactly when its value at the
empty tuple belongs to `LieModule.maxTrivSubmodule`. -/
theorem d_zero_eq_zero_iff (ω : L [⋀^Fin 0]→ₗ[R] M) :
    d R L M 0 ω = 0 ↔ ω ![] ∈ LieModule.maxTrivSubmodule R L M := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h x
    have hx : d R L M 0 ω ![x] = 0 := DFunLike.congr_fun h ![x]
    simpa only [d_zero_apply, Matrix.cons_val_zero] using hx
  · intro h
    ext v
    rw [d_zero_apply, zero_apply]
    exact h (v 0)

/-- The differential commutes with the action of a Lie algebra `L'` acting on `L` by derivations
and on `M` compatibly (`IsLieTower L' L L`, `IsLieTower L' L M`). For `L' = L` this says that the
differential is a map of `L`-modules; for an ideal `L` of `L'`, that `L'` acts on the
Chevalley–Eilenberg complex of `L` by chain maps. -/
@[simp]
theorem lie_d {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieRingModule L' L] [LieModule R L' L]
    [LieRingModule L' M] [LieModule R L' M] [IsLieTower L' L L] [IsLieTower L' L M]
    (n : ℕ) (x : L') (ω : L [⋀^Fin n]→ₗ[R] M) :
    ⁅x, d R L M n ω⁆ = d R L M n ⁅x, ω⁆ := by
  induction n with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    rw [curryLeft_lie, curryLeft_d_zero, curryLeft_d_zero, curryLeft_d_zero, leibniz_lie]
    abel
  | succ n ih =>
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    simp only [curryLeft_lie, curryLeft_d_succ, lie_sub, ih, map_sub, leibniz_lie x y ω]
    abel

/-- **The differential preserves invariant cochains**, for a Lie algebra `L'` acting on `L` by
derivations and on `M` compatibly. -/
theorem d_mem_maxTrivSubmodule {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieRingModule L' L]
    [LieModule R L' L] [LieRingModule L' M] [LieModule R L' M] [IsLieTower L' L L]
    [IsLieTower L' L M] {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ LieModule.maxTrivSubmodule R L' (L [⋀^Fin n]→ₗ[R] M)) :
    d R L M n ω ∈ LieModule.maxTrivSubmodule R L' (L [⋀^Fin (n + 1)]→ₗ[R] M) := fun x ↦ by
  rw [lie_d, hω x, _root_.map_zero]

/-- The Chevalley–Eilenberg differential squares to zero. -/
@[simp]
theorem d_d (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) : d R L M (n + 1) (d R L M n ω) = 0 := by
  induction n with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    simp [lie_d]
  | succ n ih =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    simp [lie_d, ih]

/-- The Chevalley–Eilenberg differential squares to zero, as a composite of linear maps. -/
theorem d_comp_d (n : ℕ) : d R L M (n + 1) ∘ₗ d R L M n = 0 :=
  LinearMap.ext (d_d n)

/-- Naturality of the differential: if `φ : L' → L` is a morphism of Lie algebras and
`f : M' → M` intertwines the action of each `y` on `M'` with that of `φ y` on `M`, then a relation
`ω ∘ φ = f ∘ ω'` between cochains of `L` and of `L'` passes to their differentials. -/
theorem compLinearMap_d_eq_compAlternatingMap_d {L' M' : Type*} [LieRing L'] [LieAlgebra R L']
    [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
    (φ : L' →ₗ⁅R⁆ L) {f : M' →ₗ[R] M} (hf : ∀ y m, f ⁅y, m⁆ = ⁅φ y, f m⁆) {n : ℕ}
    {ω : L [⋀^Fin n]→ₗ[R] M} {ω' : L' [⋀^Fin n]→ₗ[R] M'}
    (h : ω.compLinearMap (φ : L' →ₗ[R] L) = f.compAlternatingMap ω') :
    (d R L M n ω).compLinearMap (φ : L' →ₗ[R] L) = f.compAlternatingMap (d R L' M' n ω') := by
  have hφ (y z : L') : (φ : L' →ₗ[R] L) ⁅y, z⁆ = ⁅φ y, (φ : L' →ₗ[R] L) z⁆ := φ.map_lie y z
  -- Cartan's formula reduces the claim for `d ω` to the action of `φ y` on `ω` and, by
  -- induction, to the differential of the interior product `ι_{φ y} ω`.
  induction n with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    simpa using compLinearMap_lie_eq_compAlternatingMap_lie (hφ y) (hf y) h
  | succ n ih =>
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    have hι : (ω.curryLeft (φ y)).compLinearMap (φ : L' →ₗ[R] L) =
        f.compAlternatingMap (ω'.curryLeft y) := by
      simpa using congr(($h).curryLeft y)
    ext v
    have h₁ := congr($(compLinearMap_lie_eq_compAlternatingMap_lie (hφ y) (hf y) h) v)
    have h₂ := congr($(ih hι) v)
    simp only [curryLeft_compLinearMap, curryLeft_compAlternatingMap, curryLeft_d_succ,
      compLinearMap_apply, LinearMap.compAlternatingMap_apply, sub_apply, map_sub] at h₁ h₂ ⊢
    exact congr($h₁ - $h₂)

end Differential

/-! ### The explicit formula -/

variable {R L M}

variable [LieRingModule L M] in
/-- Splitting off the first argument in the sum of Lie actions of the Chevalley–Eilenberg
formula. -/
private theorem sum_lie_vecCons {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L)
    (w : Fin (n + 1) → L) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ⁅Matrix.vecCons x w i, ω (i.removeNth (Matrix.vecCons x w))⁆ =
      ⁅x, ω w⁆ - ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • ⁅w i, ω.curryLeft x (i.removeNth w)⁆ := by
  rw [Fin.sum_univ_succ]
  simp [Matrix.vecCons, removeNth_succ_cons, pow_succ, curryLeft_apply_apply, sub_eq_add_neg]

/-- The pairs of the Chevalley–Eilenberg formula containing the first argument `x` give the
action of `x` on the remaining arguments. -/
private theorem sum_pair_vecCons_zero {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L)
    (w : Fin (n + 1) → L) :
    ∑ j ≥ (0 : Fin (n + 1)), (-1 : ℤ) ^ ((0 : Fin (n + 1)) + j + 1 : ℕ) •
        ω (Matrix.vecCons ⁅Matrix.vecCons x w (0 : Fin (n + 1)).castSucc, Matrix.vecCons x w j.succ⁆
          (j.removeNth ((0 : Fin (n + 1)).castSucc.removeNth (Matrix.vecCons x w)))) =
      -∑ k, ω (Function.update w k ⁅x, w k⁆) := by
  simp only [← insertNth_removeNth, map_insertNth]
  simp [Matrix.vecCons, pow_succ, Finset.sum_neg_distrib]

/-- Splitting off the first argument in the sum over pairs of the Chevalley–Eilenberg formula:
the pairs containing it give the action of `x` on the remaining arguments, and the others the
corresponding sum for the interior product `ω.curryLeft x`. -/
private theorem sum_pair_vecCons {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] M) (x : L)
    (w : Fin (n + 2) → L) :
    ∑ i : Fin (n + 2), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        ω (Matrix.vecCons ⁅Matrix.vecCons x w i.castSucc, Matrix.vecCons x w j.succ⁆
          (j.removeNth (i.castSucc.removeNth (Matrix.vecCons x w)))) =
      -∑ k, ω (Function.update w k ⁅x, w k⁆) -
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω.curryLeft x (Matrix.vecCons ⁅w i.castSucc, w j.succ⁆
            (j.removeNth (i.castSucc.removeNth w))) := by
  have hsign (a b : ℕ) : (-1 : ℤ) ^ (a + 1 + (b + 1) + 1) = (-1) ^ (a + b + 1) := by ring
  conv_lhs => rw [Fin.sum_univ_succ, sum_pair_vecCons_zero]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hω (a : L) (r : Fin n → L) :
      ω (cons a (cons x r)) = -ω.curryLeft x (cons a r) := by
    have h := congr($(curryLeft_curryLeft_eq_neg ω a x) r)
    simpa [curryLeft_apply_apply, Matrix.vecCons] using h
  simp only [← succ_castSucc, Matrix.vecCons, cons_succ, removeNth_succ_cons, val_succ, hsign,
    hω, smul_neg]

variable [LieRingModule L M] [LieModule R L M] in
/-- **The Chevalley–Eilenberg formula** for the differential of a cochain of positive degree:
`(d ω)(x₀, …, xₙ₊₁) = ∑ i, (-1)^i ⁅xᵢ, ω(…, x̂ᵢ, …)⁆ + ∑_{i < j} (-1)^(i + j) ω(⁅xᵢ, xⱼ⁆, …)`,
where the pairs `i < j` are written as `(i.castSucc, j.succ)` with `i ≤ j`. -/
theorem d_succ_apply {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (v : Fin (n + 2) → L) :
    d R L M (n + 1) ω v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅v i, ω (i.removeNth v)⁆ +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  -- Split off the first argument `x` and compare with Cartan's formula `ι_x d = L_x - d ι_x`.
  induction n with
  | zero =>
    obtain ⟨x, a, rfl⟩ : ∃ x a, v = ![x, a] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    rw [← curryLeft_apply_apply, curryLeft_d_succ, sub_apply, d_zero_apply]
    have h₁ : Function.update ![a] 0 ⁅x, a⁆ = ![⁅x, a⁆] := by ext i; fin_cases i; rfl
    have h₂ : removeNth 1 ![x, a] = ![x] := by ext i; fin_cases i; rfl
    simp [Fin.sum_univ_succ, Subsingleton.elim (removeNth 0 ![a]) ![], h₁, h₂]
    abel
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w := ⟨v 0, tail v, (cons_self_tail v).symm⟩
    rw [← curryLeft_apply_apply, curryLeft_d_succ, sub_apply, lie_apply, sum_lie_vecCons, ih,
      sum_pair_vecCons]
    abel

/-! ### The complex and its cohomology -/

variable (R L M)

section Complex

variable [LieRingModule L M] [LieModule R L M]

/-- The Chevalley–Eilenberg cochain complex of `L` with coefficients in `M`, whose degree `n`
term is the module of alternating maps `L [⋀^Fin n]→ₗ[R] M`. -/
@[expose] noncomputable def cochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (L [⋀^Fin n]→ₗ[R] M))
    (fun n ↦ ModuleCat.ofHom (d R L M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero]

/-- The degree `n` term of the Chevalley–Eilenberg complex is the module of `n`-cochains. -/
@[simp]
theorem cochainComplex_X (n : ℕ) :
    (cochainComplex R L M).X n = ModuleCat.of R (L [⋀^Fin n]→ₗ[R] M) := (rfl)

/-- The differential of the Chevalley–Eilenberg complex from degree `n` to degree `n + 1`. -/
@[simp]
theorem cochainComplex_d_succ (n : ℕ) :
    (cochainComplex R L M).d n (n + 1) = ModuleCat.ofHom (d R L M n) := by
  simp [cochainComplex]

/-- The `n`-th Lie algebra cohomology of `L` with coefficients in `M`, the homology of the
Chevalley–Eilenberg complex in degree `n`. -/
noncomputable abbrev cohomology (n : ℕ) : ModuleCat R :=
  (cochainComplex R L M).homology n

variable {R L M}

/-- An `n`-cochain whose differential vanishes, as an `n`-cocycle of the Chevalley–Eilenberg
complex. -/
noncomputable def cocyclesMk {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) (hω : d R L M n ω = 0) :
    (cochainComplex R L M).cycles n :=
  (cochainComplex R L M).cyclesMk ω (n + 1) (by simp) (by
    rw [cochainComplex_d_succ]
    exact hω)

/-- `cocyclesMk` is Mathlib's cycle constructor `HomologicalComplex.cyclesMk` for the
Chevalley–Eilenberg complex. -/
theorem cocyclesMk_eq_cyclesMk {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) (hω : d R L M n ω = 0) :
    cocyclesMk ω hω = (cochainComplex R L M).cyclesMk ω (n + 1) (by simp) (by
      rw [cochainComplex_d_succ]
      exact hω) :=
  (rfl)

/-- The cocycle `cocyclesMk ω hω` is the cochain `ω`. -/
@[simp]
theorem iCycles_cocyclesMk {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) (hω : d R L M n ω = 0) :
    ((cochainComplex R L M).iCycles n).hom (cocyclesMk ω hω) = ω :=
  (cochainComplex R L M).i_cyclesMk ω (n + 1) (by simp) _

end Complex

/-! ### Comparison with the low-degree cochains -/

/-- One-cochains are linear maps. -/
def oneCochainEquiv : (L [⋀^Fin 1]→ₗ[R] M) ≃ₗ[R] oneCochain R L M :=
  { (ofSubsingleton R L M 0).symm with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

variable {R L M}

/-- The linear map attached to a one-cochain is its value on one-element tuples. -/
@[simp]
theorem oneCochainEquiv_apply (ω : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    oneCochainEquiv R L M ω x = ω ![x] :=
  congrArg ω (funext fun i ↦ by fin_cases i; rfl)

/-- The one-cochain attached to a linear map evaluates it on the unique entry. -/
@[simp]
theorem oneCochainEquiv_symm_apply (f : oneCochain R L M) (v : Fin 1 → L) :
    (oneCochainEquiv R L M).symm f v = f (v 0) := (rfl)

variable (R L M)

/-- Two-cochains are alternating bilinear maps. -/
def twoCochainEquiv : (L [⋀^Fin 2]→ₗ[R] M) ≃ₗ[R] twoCochain R L M where
  toFun ω := ⟨(oneCochainEquiv R L M).toLinearMap ∘ₗ ω.curryLeft, fun x ↦ by
    simp⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun c := uncurryLeft ((oneCochainEquiv R L M).symm.toLinearMap ∘ₗ c.val) fun x ↦ by
    ext r
    simp
  left_inv ω := by
    ext v
    rw [uncurryLeft_apply]
    simp [Matrix.vecCons]
  right_inv c := by
    ext x y
    simp

variable {R L M}

/-- The bilinear map attached to a two-cochain is its value on pairs. -/
@[simp]
theorem twoCochainEquiv_apply (ω : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    twoCochainEquiv R L M ω x y = ω ![x, y] :=
  (oneCochainEquiv_apply (ω.curryLeft x) y).trans (curryLeft_apply_apply ω x ![y])

/-- The two-cochain attached to an alternating bilinear map evaluates it on the two entries. -/
@[simp]
theorem twoCochainEquiv_symm_apply (c : twoCochain R L M) (v : Fin 2 → L) :
    (twoCochainEquiv R L M).symm c v = c (v 0) (v 1) := by
  simp [twoCochainEquiv, tail]

variable [LieRingModule L M] [LieModule R L M]

/-- In degree zero, the differential is the differential `d₀₁` from the module to
one-cochains. -/
theorem oneCochainEquiv_d_zero (ω : L [⋀^Fin 0]→ₗ[R] M) :
    oneCochainEquiv R L M (d R L M 0 ω) = d₀₁ R L M (ω ![]) := by
  ext x
  simp [d_zero_apply]

/-- In degree one, the differential is Mathlib's `d₁₂`. -/
theorem twoCochainEquiv_d_one (ω : L [⋀^Fin 1]→ₗ[R] M) :
    twoCochainEquiv R L M (d R L M 1 ω) = d₁₂ R L M (oneCochainEquiv R L M ω) := by
  ext x y
  have h : removeNth 1 ![x, y] = ![x] := by ext i; fin_cases i; rfl
  simp [d_succ_apply, Fin.sum_univ_succ, h]
  abel

/-- In degree two, the differential is Mathlib's `d₂₃`, which takes values in all trilinear
maps. -/
theorem d₂₃_twoCochainEquiv (ω : L [⋀^Fin 2]→ₗ[R] M) (x y z : L) :
    d₂₃ R L M (twoCochainEquiv R L M ω) x y z = d R L M 2 ω ![x, y, z] := by
  have h₁ : removeNth 1 ![x, y, z] = ![x, z] := by ext i; fin_cases i <;> rfl
  have h₂ : removeNth 2 ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
  have h₃ : removeNth 1 ![y, z] = ![y] := by ext i; fin_cases i; rfl
  have h₄ : removeNth 1 ![x, z] = ![x] := by ext i; fin_cases i; rfl
  have h₅ : Finset.Ici (1 : Fin 2) = {1} := by decide
  simp [d_succ_apply, Fin.sum_univ_succ, h₁, h₂, h₃, h₄, h₅]
  abel

/-! ### Cohomology in degree zero -/

open CategoryTheory

variable (R L M)

/-- Evaluation on the empty tuple maps the kernel of the degree-zero Chevalley–Eilenberg
differential onto `LieModule.maxTrivSubmodule`. -/
theorem map_ker_d_zero :
    (d R L M 0).ker.map
      (constLinearEquivOfIsEmpty (R' := R) (ι := Fin 0) (M'' := L) (N'' := M)).symm.toLinearMap =
      LieModule.maxTrivSubmodule R L M := by
  let e : (L [⋀^Fin 0]→ₗ[R] M) ≃ₗ[R] M := (constLinearEquivOfIsEmpty (R' := R) (ι := Fin 0)).symm
  refine Submodule.ext fun m ↦ ?_
  obtain ⟨ω, rfl⟩ := e.surjective m
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    ← (oneCochainEquiv R L M).map_eq_zero_iff, oneCochainEquiv_d_zero]
  have hω : e ω = ω ![] := constLinearEquivOfIsEmpty_symm_apply_nil ω
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule, LinearMap.ext_iff]
  simp only [d₀₁_apply, LinearMap.zero_apply, hω]

/-- Evaluating a Chevalley–Eilenberg `0`-cocycle on the empty tuple identifies the kernel of
the first differential with the invariant submodule. -/
def kerDZeroEquiv : (d R L M 0).ker ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  (constLinearEquivOfIsEmpty (R' := R) (ι := Fin 0)).symm.ofSubmodules _ _
    (map_ker_d_zero R L M)

/-- The invariant vector of a Chevalley–Eilenberg `0`-cocycle is its value on the empty tuple. -/
@[simp]
theorem coe_kerDZeroEquiv_apply (z : (d R L M 0).ker) :
    (kerDZeroEquiv R L M z : M) = (z : L [⋀^Fin 0]→ₗ[R] M) ![] := by
  rw [kerDZeroEquiv, LinearEquiv.ofSubmodules_apply]
  exact constLinearEquivOfIsEmpty_symm_apply_nil z.val

/-- The `0`-cocycle corresponding to an invariant vector is constant with that value. -/
@[simp]
theorem coe_kerDZeroEquiv_symm_apply
    (m : ↥(LieModule.maxTrivSubmodule R L M)) (x : Fin 0 → L) :
    ((kerDZeroEquiv R L M).symm m : L [⋀^Fin 0]→ₗ[R] M) x = (m : M) := by
  rw [Subsingleton.elim x ![]]
  rw [← coe_kerDZeroEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The degree-zero Chevalley–Eilenberg cohomology `H⁰(L, M)` is the module of
`L`-invariant vectors in `M`. -/
noncomputable def cohomologyZeroEquiv : cohomology R L M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  (cochainComplex R L M).homologyEquivOfIncomingDEqZero (i := 0) (k := 1) (by simp) (by simp)
    (constLinearEquivOfIsEmpty (R' := R) (ι := Fin 0)).symm
    ((cochainComplex R L M).shape 0 0 (by simp))
    (by
      rw [cochainComplex_d_succ]
      exact map_ker_d_zero R L M)

/-- The class of a Chevalley–Eilenberg `0`-cocycle corresponds to its value on the empty tuple. -/
@[simp]
theorem cohomologyZeroEquiv_homologyπ_apply (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M ((cochainComplex R L M).homologyπ 0 z) : M) =
      DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) (((cochainComplex R L M).iCycles 0).hom z) ![] := by
  let ω : L [⋀^Fin 0]→ₗ[R] M := ((cochainComplex R L M).iCycles 0).hom z
  rw [cohomologyZeroEquiv]
  refine (HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ _ _ _ _ _ _ z).trans ?_
  exact constLinearEquivOfIsEmpty_symm_apply_nil ω

/-- If a `0`-cocycle evaluates to an invariant vector, the inverse of `cohomologyZeroEquiv`
sends that vector to the class of the cocycle. -/
theorem cohomologyZeroEquiv_symm_apply (m : LieModule.maxTrivSubmodule R L M)
    (z : (cochainComplex R L M).cycles 0)
    (hz : DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M)
      (((cochainComplex R L M).iCycles 0).hom z) ![] = (m : M)) :
    (cohomologyZeroEquiv R L M).symm m = (cochainComplex R L M).homologyπ 0 z :=
  (LinearEquiv.symm_apply_eq _).2
    (Subtype.ext ((cohomologyZeroEquiv_homologyπ_apply R L M z).trans hz).symm)

/-- Under `cohomologyZeroEquiv`, the invariant vector `m` represents the class of `z` exactly
when it is the value of `z` on the empty tuple. -/
@[simp]
theorem cohomologyZeroEquiv_symm_apply_eq_homologyπ_iff
    {m : LieModule.maxTrivSubmodule R L M} (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M).symm m = (cochainComplex R L M).homologyπ 0 z ↔
      (m : M) =
        DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) (((cochainComplex R L M).iCycles 0).hom z) ![] := by
  rw [LinearEquiv.symm_apply_eq, ← Subtype.coe_inj, cohomologyZeroEquiv_homologyπ_apply]

end TauCeti.LieModule.Cohomology
