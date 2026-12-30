/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Generalized eigenspaces of endomorphisms acting by scalars on graded pieces

Let `F : ℤ → Submodule R M` be an exhaustive decreasing filtration and `f` an endomorphism of `M`
acting on each graded piece `F i / F (i + 1)` by a scalar `c i`, that is,
`f x - c i • x ∈ F (i + 1)` for `x ∈ F i`. Suppose the scalar is `a` on the `k` bottom pieces
`F i / F (i + 1)`, `m ≤ i < m + k`, with `F (m + k) = 0`, and that `a - c i` is a unit for every
`i < m`. Then the generalized `a`-eigenspace of `f` is the step `F m`, and `(f - a) ^ k` already
kills it (`Module.End.maxGenEigenspace_eq_of_apply_sub_smul_mem`,
`Module.End.genEigenspace_eq_of_apply_sub_smul_mem`). The pieces `F i / F (i + 1)` with `i < m`
contribute nothing: on them `f - a` differs from `f - c i` by the unit `a - c i`, so a generalized
`a`-eigenvector in `F i` lies in `F (i + 1)`, and hence, step by step, in `F m`
(`Module.End.maxGenEigenspace_le_of_apply_sub_smul_mem`). In particular every
endomorphism commuting with `f` preserves `F m`
(`Module.End.mapsTo_of_commute_of_apply_sub_smul_mem`).

When `k = 2`, the block `F m` is an extension of the graded piece `F m / F (m + 1)` by
`F (m + 1)`, and `f - a` vanishes on both, so `(f - a) ^ 2 = 0` on `F m` and `f - a` factors
through a map `F m / F (m + 1) → F (m + 1)`, the nilpotent part of `f` on the block. This map is
`Submodule.Subquotient.lift (f - a • 1)`, for the general construction
`Submodule.Subquotient.lift g`: the map `p / q → r` induced by a linear map `g` sending `p` into
`r` and killing `p ⊓ q`. It is the unique map through which `g` factors
(`Submodule.Subquotient.eq_lift_iff`), it is natural for maps compatible with `g`
(`Submodule.Subquotient.restrict_comp_lift`), and it vanishes exactly when `g` kills `p`
(`Submodule.Subquotient.lift_eq_zero_iff`). For a finitely semisimple `f` the nilpotent part
vanishes on any block inside the generalized eigenspace
(`Module.End.IsFinitelySemisimple.subquotientLift_sub_smul_one_eq_zero`), while for the Jordan
block `[[a, 1], [0, a]]` with its flag it does not; the scalars on the graded pieces do not
determine it.

If the scalars are pairwise distinct modulo every maximal ideal, that is, the differences
`c i - c j` are units, there are no repeated blocks and the filtration splits. For a filtration
`F : ℕ → Submodule R M` with `F 0 = M` and `F N = 0`, the step `F n` is the sum of the
eigenspaces of `f` for `c i`, `n ≤ i < N` (`Module.End.eq_iSup_eigenspace_of_apply_sub_smul_mem`),
and an endomorphism that commutes with `f` and acts on `F i / F (i + 1)` by the scalar `d` acts by
`d` on the whole eigenspace of `f` for `c i`
(`Module.End.eigenspace_le_eigenspace_of_commute_of_apply_sub_smul_mem`). So commuting
endomorphisms with scalar graded pieces are split by the same decomposition.

With a repeated scalar, this is the linear algebra of the repeated Sen block of Boxer, Calegari,
Gee and Pilloni. There
`f` is the Sen operator `Θ` on the ordinary part `V ⊗ ℂ_p` of completed cohomology of `GSp₄` at
the weight `λ = (1, 1; w)`, with its four-step filtration whose graded pieces `Gr³, Gr², Gr¹, Gr⁰`
(from the bottom) carry the Sen scalars `a, a, a - 1, a - 1` for `a = -1 - w/2`. The theorems
above, with `k = 2`, identify the generalized eigenspace `V_a` with the bottom extension
`0 → Gr³ → V_a → Gr² → 0`, prove `(Θ - a) ^ 2 = 0` on it, and give the induced map
`N_a : Gr² → Gr³`.

## References

* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645, §4.10.8.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : End R M}
  {F : ℤ → Submodule R M}

/-- If `f` acts by the scalar `a` on the graded pieces `F i / F (i + 1)`, `m ≤ i < m + k`, then
`(f - a) ^ k` sends `F m` into `F (m + k)`. -/
theorem pow_sub_smul_one_apply_mem {a : R} {m : ℤ} {k : ℕ}
    (hc : ∀ i, m ≤ i → i < m + k → ∀ x ∈ F i, f x - a • x ∈ F (i + 1)) {x : M} (hx : x ∈ F m) :
    ((f - a • 1) ^ k) x ∈ F (m + k) := by
  induction k generalizing m x with
  | zero => simpa using hx
  | succ k ih =>
    have hy : (f - a • 1) x ∈ F (m + 1) := by
      simpa using hc m le_rfl (by omega) x hx
    have h := ih (m := m + 1) (fun i hi hik ↦ hc i (by omega) (by push_cast at hik ⊢; omega)) hy
    rw [pow_succ, mul_apply_eq_comp, show m + ((k + 1 : ℕ) : ℤ) = m + 1 + k by push_cast; ring]
    exact h

/-- If `f` acts by the scalar `a` on the graded pieces `F i / F (i + 1)`, `m ≤ i < m + k`, and
`F (m + k) = 0`, then `(f - a) ^ k` kills `F m`. -/
theorem le_genEigenspace_of_apply_sub_smul_mem {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i, m ≤ i → i < m + k → ∀ x ∈ F i, f x - a • x ∈ F (i + 1)) :
    F m ≤ f.genEigenspace a k := fun x hx ↦ by
  rw [mem_genEigenspace_nat, LinearMap.mem_ker, ← Submodule.mem_bot R, ← hbot]
  exact pow_sub_smul_one_apply_mem hc hx

/-- Let `f` act on the graded pieces `F i / F (i + 1)`, `i < n`, of a family of submodules indexed
by `ℕ` by scalars `c i` with `a - c i` a unit, and let `N ≤ F 0` be a submodule stable under `f`.
Then the generalized `a`-eigenvectors of `f` in `N` lie in `F n`. The family need not be
decreasing. -/
theorem maxGenEigenspace_inf_le_of_apply_sub_smul_mem_nat {F : ℕ → Submodule R M}
    {N : Submodule R M} (hN : N ≤ N.comap f) (hNF : N ≤ F 0) {c : ℕ → R} {a : R} {n : ℕ}
    (hc : ∀ i < n, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1)) (hu : ∀ i < n, IsUnit (a - c i)) :
    f.maxGenEigenspace a ⊓ N ≤ F n := by
  induction n with
  | zero => exact inf_le_right.trans hNF
  | succ n ih =>
    have hle := ih (fun i hi ↦ hc i (by omega)) fun i hi ↦ hu i (by omega)
    rintro x ⟨hx, hxN⟩
    obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace a x).1 hx
    induction k generalizing x with
    | zero => simp_all
    | succ k ihk =>
      -- `(a - c n) x = (f x - c n x) - (f x - a x)`, and `f x - a x` is killed by `(f - a) ^ k`
      rw [pow_succ, mul_apply_eq_comp] at hk
      have hy := ihk ((f.mem_maxGenEigenspace a _).2 ⟨k, hk⟩)
        (by simpa using sub_mem (Submodule.mem_comap.1 (hN hxN)) (N.smul_mem a hxN)) hk
      refine (Submodule.smul_mem_iff_of_isUnit _ (hu n n.lt_succ_self)).1 ?_
      convert sub_mem (hc n n.lt_succ_self x (hle ⟨hx, hxN⟩)) hy using 1
      simp [sub_smul]

/-- Let `F 0 = M` and let `f` act on the graded pieces `F i / F (i + 1)`, `i < n`, by scalars `c i`
with `a - c i` a unit. Then the generalized `a`-eigenspace of `f` is contained in `F n`. This is the
analogue of `Module.End.maxGenEigenspace_le_of_apply_sub_smul_mem` for filtrations indexed by `ℕ`,
which need not be decreasing here. -/
theorem maxGenEigenspace_le_of_apply_sub_smul_mem_nat {F : ℕ → Submodule R M} (htop : F 0 = ⊤)
    {c : ℕ → R} {a : R} {n : ℕ} (hc : ∀ i < n, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < n, IsUnit (a - c i)) : f.maxGenEigenspace a ≤ F n := by
  simpa using maxGenEigenspace_inf_le_of_apply_sub_smul_mem_nat (N := ⊤) (by simp) htop.ge hc hu

/-- Let `F` be an exhaustive decreasing filtration on which `f` acts on each graded piece
`F i / F (i + 1)`, `i < m`, by a scalar `c i` with `a - c i` a unit. Then the generalized
`a`-eigenspace of `f` is contained in `F m`. -/
theorem maxGenEigenspace_le_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} (hc : ∀ i < m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < m, IsUnit (a - c i)) : f.maxGenEigenspace a ≤ F m := by
  intro x hx
  obtain ⟨m₀, hm₀⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1 (hex ▸ Submodule.mem_top)
  rcases le_or_gt m m₀ with h | h
  · exact hF h hm₀
  obtain ⟨n, rfl⟩ := Int.le.dest h.le
  -- `F m₀` is stable under `f`, so the steps `F (m₀ + i)`, `i : ℕ`, suffice
  refine maxGenEigenspace_inf_le_of_apply_sub_smul_mem_nat (F := fun i : ℕ ↦ F (m₀ + i))
    (N := F m₀) (c := fun i ↦ c (m₀ + i)) (fun y hy ↦ ?_) (by simp)
    (fun i hi y hy ↦ by simpa [add_assoc] using hc _ (by omega) y hy)
    (fun i hi ↦ hu _ (by omega)) ⟨hx, hm₀⟩
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ (c m₀) hy)).1
    (hF (by omega) (hc m₀ (by omega) y hy))

/-- **The generalized eigenspace of an endomorphism acting by scalars on graded pieces.** Let `F`
be an exhaustive decreasing filtration with `F (m + k) = 0`, and let `f` act on each graded piece
`F i / F (i + 1)` by a scalar `c i`, equal to `a` for `m ≤ i < m + k`, with `a - c i` a unit for
`i < m`. Then the generalized `a`-eigenspace of `f` is `F m`. -/
theorem maxGenEigenspace_eq_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i < m + k, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (ha : ∀ i, m ≤ i → i < m + k → c i = a) (hu : ∀ i < m, IsUnit (a - c i)) :
    f.maxGenEigenspace a = F m :=
  le_antisymm (maxGenEigenspace_le_of_apply_sub_smul_mem hF hex (fun i hi ↦ hc i (by omega)) hu)
    ((le_genEigenspace_of_apply_sub_smul_mem hbot fun i hi hik ↦ ha i hi hik ▸ hc i hik).trans
      (f.genEigenspace_le_maximal a k))

/-- Under the hypotheses of `Module.End.maxGenEigenspace_eq_of_apply_sub_smul_mem`, the kernel of
`(f - a) ^ k` is already `F m`, so `(f - a) ^ k` vanishes on the generalized `a`-eigenspace. -/
theorem genEigenspace_eq_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i < m + k, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (ha : ∀ i, m ≤ i → i < m + k → c i = a) (hu : ∀ i < m, IsUnit (a - c i)) :
    f.genEigenspace a k = F m :=
  le_antisymm
    ((f.genEigenspace_le_maximal a k).trans
      (maxGenEigenspace_eq_of_apply_sub_smul_mem hF hex hbot hc ha hu).le)
    (le_genEigenspace_of_apply_sub_smul_mem hbot fun i hi hik ↦ ha i hi hik ▸ hc i hik)

/-- Under the hypotheses of `Module.End.maxGenEigenspace_eq_of_apply_sub_smul_mem`, every
endomorphism commuting with `f` preserves `F m`, whether or not it preserves the other steps. -/
theorem mapsTo_of_commute_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i < m + k, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (ha : ∀ i, m ≤ i → i < m + k → c i = a) (hu : ∀ i < m, IsUnit (a - c i)) {g : End R M}
    (hfg : Commute f g) : Set.MapsTo g (F m) (F m) := by
  rw [← maxGenEigenspace_eq_of_apply_sub_smul_mem hF hex hbot hc ha hu]
  exact mapsTo_maxGenEigenspace_of_comm hfg a

/-- For a finitely semisimple `f`, the map `p / q → r` induced by `f - a` vanishes on every `p`
inside the generalized `a`-eigenspace: a semisimple endomorphism has no nilpotent part. -/
theorem IsFinitelySemisimple.subquotientLift_sub_smul_one_eq_zero (hf : f.IsFinitelySemisimple)
    {a : R} {p q r : Submodule R M} (hpa : p ≤ f.maxGenEigenspace a)
    (hp : p ≤ r.comap (f - a • 1)) (hq : p ⊓ q ≤ LinearMap.ker (f - a • 1)) :
    Submodule.Subquotient.lift (f - a • 1) hp hq = 0 := by
  rw [Submodule.Subquotient.lift_eq_zero_iff]
  intro x hx
  have h := hf.maxGenEigenspace_eq_eigenspace a ▸ hpa hx
  rw [mem_eigenspace_iff] at h
  simp [h]

/-! ### Distinct scalars -/

section Distinct

open Polynomial Finset

variable {F : ℕ → Submodule R M} {c : ℕ → R}

/-- If `f` acts by the scalar `c i` on the graded pieces `F i / F (i + 1)`, `m ≤ i < n`, then
`∏ (f - c i)`, over `m ≤ i < n`, sends `F m` into `F n`. -/
theorem aeval_prod_X_sub_C_apply_mem {m n : ℕ} (hmn : m ≤ n)
    (hc : ∀ i, m ≤ i → i < n → ∀ x ∈ F i, f x - c i • x ∈ F (i + 1)) {x : M} (hx : x ∈ F m) :
    aeval f (∏ i ∈ Ico m n, (X - C (c i))) x ∈ F n := by
  induction n, hmn using Nat.le_induction with
  | base => simpa using hx
  | succ n hmn ih =>
    rw [prod_Ico_succ_top hmn, mul_comm]
    simpa using hc n hmn n.lt_succ_self _ (ih fun i hi hin ↦ hc i hi (by omega))

/-- If `f` acts on the graded pieces `F i / F (i + 1)`, `m ≤ i < n`, by scalars `c i` with
`a - c i` a unit, and `F n = 0`, then `F m` contains no nonzero generalized eigenvector of `f` for
`a`. -/
theorem disjoint_maxGenEigenspace_of_apply_sub_smul_mem {a : R} {m n : ℕ} (hmn : m ≤ n)
    (hbot : F n = ⊥) (hc : ∀ i, m ≤ i → i < n → ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i, m ≤ i → i < n → IsUnit (a - c i)) :
    Disjoint (f.maxGenEigenspace a) (F m) := by
  refine Submodule.disjoint_def.2 fun x hx hxm ↦ ?_
  obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace a x).1 hx
  have h := aeval_prod_X_sub_C_apply_mem hmn hc hxm
  rw [hbot, Submodule.mem_bot] at h
  -- `x` is killed by `(f - a) ^ k` and by `∏ (f - c i)`, and these polynomials are coprime
  have hcop : IsCoprime ((X - C a) ^ k) (∏ i ∈ Ico m n, (X - C (c i))) :=
    (IsCoprime.prod_right fun i hi ↦ isCoprime_X_sub_C_of_isUnit_sub
      (hu i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2)).pow_left
  exact Submodule.disjoint_def.1 (disjoint_ker_aeval_of_isCoprime f hcop) x
    (by simpa [Algebra.algebraMap_eq_smul_one] using hk) h

/-- **A filtration with distinct scalars on its graded pieces splits.** Let `F 0 = M` and
`F N = 0`, and let `f` act on `F i / F (i + 1)` by scalars `c i`, `i < N`, whose differences are
units. Then `F n` is the sum of the eigenspaces of `f` for `c i`, `n ≤ i < N`. -/
theorem eq_iSup_eigenspace_of_apply_sub_smul_mem (htop : F 0 = ⊤) {n N : ℕ} (hn : n ≤ N)
    (hbot : F N = ⊥) (hc : ∀ i < N, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : (Set.Iio N).Pairwise fun i j ↦ IsUnit (c i - c j)) :
    F n = ⨆ i ∈ Ico n N, f.eigenspace (c i) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · have h := aeval_prod_X_sub_C_apply_mem hn (fun i _ ↦ hc i) hx
    rw [hbot, Submodule.mem_bot, ← LinearMap.mem_ker, ← iSup_ker_aeval_eq_ker_aeval_prod] at h
    · simpa [eigenspace_def, Algebra.algebraMap_eq_smul_one] using h
    · intro i hi j hj hij
      exact isCoprime_X_sub_C_of_isUnit_sub (hu (mem_Ico.1 hi).2 (mem_Ico.1 hj).2 hij)
  · obtain ⟨hni, hiN⟩ := mem_Ico.1 hi
    exact f.eigenspace_le_maxGenEigenspace.trans <|
      maxGenEigenspace_le_of_apply_sub_smul_mem_nat htop (fun j hj ↦ hc j (by omega))
        fun j hj ↦ hu hiN (Set.mem_Iio.2 (by omega)) (by omega)

/-- Let `F 0 = M` and `F N = 0`, let `f` act on the graded pieces `F j / F (j + 1)`, `j < N`, by
scalars `c j`, and let `i < N` be such that `c i - c j` is a unit for `j ≠ i`. If `g` commutes with
`f` and acts on `F i / F (i + 1)` by the scalar `d`, then it acts by `d` on the eigenspace of `f`
for `c i`. -/
theorem eigenspace_le_eigenspace_of_commute_of_apply_sub_smul_mem
    (htop : F 0 = ⊤) {i N : ℕ} (hi : i < N) (hbot : F N = ⊥)
    (hc : ∀ j < N, ∀ x ∈ F j, f x - c j • x ∈ F (j + 1))
    (hu : ∀ j < N, j ≠ i → IsUnit (c i - c j)) {g : End R M} (hfg : Commute f g) {d : R}
    (hd : ∀ x ∈ F i, g x - d • x ∈ F (i + 1)) : f.eigenspace (c i) ≤ g.eigenspace d := by
  intro x hx
  have hxF := maxGenEigenspace_le_of_apply_sub_smul_mem_nat htop (fun j hj ↦ hc j (by omega))
    (fun j hj ↦ hu j (by omega) hj.ne) (f.eigenspace_le_maxGenEigenspace hx)
  -- `g x - d x` is an eigenvector of `f` for `c i` in `F (i + 1)`, hence zero
  exact mem_eigenspace_iff.2 <| sub_eq_zero.1 <| Submodule.disjoint_def.1
    ((disjoint_maxGenEigenspace_of_apply_sub_smul_mem hi hbot (fun j _ ↦ hc j)
      fun j hij hj ↦ hu j hj (by omega)).mono_left f.eigenspace_le_maxGenEigenspace) _
    (sub_mem (mapsTo_genEigenspace_of_comm hfg _ _ hx) (Submodule.smul_mem _ _ hx)) (hd x hxF)

end Distinct

end Module.End
