/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors

/-!
# Parabolic elements on the adelic vectors of an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, along `p`. The adelic Levi elements `m(a, g₀)` and the adelic
unipotent elements `n(c, b)` of `D` act on the adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and
`x⁻¹ ι x₀ w` of the splitting through the matrix identities of the adelic frames. Conversely, the
elements of `G(s)` that fix the adelic frame `k` and move the core only by vectors of `k` are
exactly the adelic unipotent elements, and an element mapping `k` to `k a` with core block `g₀`
is `n(c, b) m(a, g₀)`.

## Main results

* `TauCeti.IsotropicSplitting.adelicLevi_smul_kVec`,
  `TauCeti.IsotropicSplitting.adelicLevi_smul_coreVec`,
  `TauCeti.IsotropicSplitting.adelicLevi_smul_lVec`: `m(a, g₀)` acts by `a` on `k`, by `g₀` on the
  core and by `(a⁻¹)*` on `l`.
* `TauCeti.IsotropicSplitting.adelicLevi_smul_lVec_adelicMulVec_conjTranspose`: `m(a, g₀)` moves
  `x⁻¹ l (a* a')` to `x⁻¹ l a'`.
* `TauCeti.IsotropicSplitting.adelicUnipotent_smul_kVec`,
  `TauCeti.IsotropicSplitting.adelicUnipotent_smul_coreVec`: `n(c, b)` fixes `k` and moves the
  core vector `x⁻¹ ι x₀ w` to `x⁻¹(ι x₀ w + k (c* ε w))`.
* `TauCeti.IsotropicSplitting.adelicUnipotent_smul_smul_lVec`: for `Z + Z* = c* ε c`,
  `n(c, j Z)` moves `x⁻¹ l a` to `x⁻¹(l a - ι x₀ (c a) - k (Z a))`.
* `TauCeti.IsotropicSplitting.exists_eq_unipotent_iff_mulVec`: for a splitting of matrices over a
  ring, the unipotent elements are the elements of the unitary group fixing every vector `k v`
  and moving every core vector `ι w` by a vector `k b`.
* `TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_iff`: the same characterization of the
  adelic unipotent elements on the adelic vectors.
* `TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi`: an element mapping `k` to
  `k a` with core block `g₀` is `n(c, b) m(a, g₀)`.

## References

The action of the parabolic elements on the frames is used throughout
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The characterization of the unipotent
elements follows `New.Space.Splitting.exists_eq_radicalElement_iff` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of the same repository and commit.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

section Matrix

variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (S : IsotropicSplitting A A₀ p) {j : Rˣ}
  (hj : star (j : R) = -j)

/-- **The unipotent elements, on vectors**: an element `g` of the unitary group of `A` is a
unipotent element `n(c, b)` exactly when it fixes every vector `k v` and moves every core vector
`ι w` by a vector `k b`. -/
theorem exists_eq_unipotent_iff_mulVec (g : unitaryGroupOf A) :
    (∃ (c : Matrix n₀ p R) (b : Matrix p p R), g = S.unipotent hj c b) ↔
      (∀ v, ((g : GL n R) : Matrix n n R) *ᵥ (S.k *ᵥ v) = S.k *ᵥ v) ∧
        ∀ w, ∃ b, ((g : GL n R) : Matrix n n R) *ᵥ (S.ι *ᵥ w) = S.ι *ᵥ w + S.k *ᵥ b := by
  refine ⟨?_, fun ⟨hk, hι⟩ ↦ (S.exists_eq_unipotent_iff hj g).2 ⟨?_, ?_⟩⟩
  · rintro ⟨c, b, rfl⟩
    refine ⟨fun v ↦ by rw [mulVec_mulVec, unipotent_mul_k], fun w ↦ ⟨(cᴴ * A₀) *ᵥ w, ?_⟩⟩
    rw [mulVec_mulVec, unipotent_mul_ι, add_mulVec, mulVec_mulVec]
  · exact ext_of_mulVec_single fun i ↦ by rw [← mulVec_mulVec, hk]
  · refine ext_of_mulVec_single fun i ↦ ?_
    obtain ⟨b, hb⟩ := hι (Pi.single i 1)
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      ιCoord_mul_ι, ιCoord_mul_k, one_mulVec, zero_mulVec, add_zero]

end Matrix

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- The adelic Levi element `m(a, g₀)` moves the vector `x⁻¹ k b` of the frame `k` to
`x⁻¹ k (a b)`. -/
@[simp]
theorem adelicLevi_smul_kVec
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.kVec b =
      D.kVec (Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E)),
        (x.1.2 : Matrix p p 𝔸ᶠ[E])) b) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, kVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicLevi_fst, adelicLevi_snd, mulVec_mulVec, levi_mul_k]

/-- The adelic Levi element `m(a, g₀)` moves the core vector `x⁻¹ ι x₀ w` to `x⁻¹ ι x₀ (g₀ w)`. -/
@[simp]
theorem adelicLevi_smul_coreVec
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.coreVec w = D.coreVec (x.2 • w) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, adelicUnitaryGroup.smul_eq_mulVec, coreVec_apply,
    coreVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicLevi_fst, adelicLevi_snd, mulVec_mulVec, levi_mul_ι,
      MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart]

/-- The adelic Levi element `m(a, g₀)` moves the vector `x⁻¹ l a'` of the frame `l` to
`x⁻¹ l ((a⁻¹)* a')`. -/
@[simp]
theorem adelicLevi_smul_lVec
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.lVec a =
      D.lVec (Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E))⁻¹ᴴ,
        (x.1.2 : Matrix p p 𝔸ᶠ[E])⁻¹ᴴ) a) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, lVec_apply, lVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicLevi_fst, adelicLevi_snd, mulVec_mulVec, levi_mul_l]

/-- The adelic Levi element `m(a, g₀)` moves `x⁻¹ l (a* a')` to `x⁻¹ l a'`. -/
theorem adelicLevi_smul_lVec_adelicMulVec_conjTranspose
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.lVec (Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ,
      (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ) a) = D.lVec a := by
  simp [mulVec_mulVec, ← conjTranspose_mul, ← coe_units_inv, ← Units.val_mul]

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The adelic unipotent element `n(c, b)` fixes the vectors `x⁻¹ k v` of the frame `k`. -/
@[simp]
theorem adelicUnipotent_smul_kVec
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (v : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj c b • D.kVec v = D.kVec v := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd, mulVec_mulVec, unipotent_mul_k]

/-- The adelic unipotent element `n(c, b)` moves the core vector `x⁻¹ ι x₀ w` to
`x⁻¹(ι x₀ w + k (c* ε w))`, where `ε` is `diag(s₀)` at the infinite places and `1_{n₀}` at the
finite places. -/
@[simp]
theorem adelicUnipotent_smul_coreVec
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj c b • D.coreVec w = D.coreVec w + D.kVec (Prod.adelicMulVec
      (c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), c.2ᴴ) w) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec]
  simp only [kVec_apply, coreVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd, mulVec_mulVec, unipotent_mul_ι,
      Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, Matrix.mul_one]

/-- For adelic matrices `c` and `Z` with `Z + Z* = c* ε c` in each component, where `ε` is
`diag(s₀)` at the infinite places and `1_{n₀}` at the finite places, the adelic unipotent element
`n(c, j Z)` moves the vector `x⁻¹ l a` of the frame `l` to `x⁻¹(l a - ι x₀ (c a) - k (Z a))`. -/
theorem adelicUnipotent_smul_smul_lVec
    {c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    {Z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (hZ₁ : Z.1 + Z.1ᴴ = c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c.1)
    (hZ₂ : Z.2 + Z.2ᴴ = c.2ᴴ * c.2) (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj c (algebraMap E (InfiniteAdeleRing E) j • Z.1,
        algebraMap E 𝔸ᶠ[E] j • Z.2) • D.lVec a =
      D.lVec a - D.coreVec (c.adelicMulVec a) - D.kVec (Z.adelicMulVec a) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec]
  simp only [kVec_apply, lVec_apply, coreVec_apply, Prod.adelicMulVec_apply]
  have h₁ := D.infiniteSplitting.unipotent_smul_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) hZ₁
  have h₂ := D.finiteSplitting.unipotent_smul_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (c := c.2) (Z := Z.2)
    (by rw [Matrix.mul_one, hZ₂])
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at h₁ h₂
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd, mulVec_mulVec, h₁, h₂, Prod.fst_sub,
      Prod.snd_sub, Matrix.sub_mulVec]

/-- **The adelic unipotent elements are the elements fixing `k` with trivial core block**: an
element `u` of `G(s)` is an adelic unipotent element `n(c, b)` exactly when it fixes every vector
`x⁻¹ k v` of the adelic frame `k` and moves every core vector `x⁻¹ ι x₀ w` by a vector of `k`. -/
theorem exists_eq_adelicUnipotent_iff (u : adelicUnitaryGroup E s) :
    (∃ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
      (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]), u = D.adelicUnipotent hj c b) ↔
      (∀ v, u • D.kVec v = D.kVec v) ∧ ∀ w, ∃ b, u • D.coreVec w = D.coreVec w + D.kVec b := by
  refine ⟨?_, fun ⟨hk, hcore⟩ ↦ ?_⟩
  · rintro ⟨c, b, rfl⟩
    exact ⟨D.adelicUnipotent_smul_kVec hj c b, fun w ↦ ⟨_, D.adelicUnipotent_smul_coreVec hj c b w⟩⟩
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, coreVec_apply, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add] at hk hcore
  -- Componentwise, `u` fixes `k` and moves the core by vectors of `k`, so it is unipotent.
  obtain ⟨c₁, b₁, h₁⟩ := (D.infiniteSplitting.exists_eq_unipotent_iff_mulVec
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
    (adelicUnitaryGroup.infinitePart E s u)).2
    ⟨fun v ↦ by simpa only [adelicUnitaryGroup.coe_infinitePart] using (hk (v, 0)).1,
      fun w ↦ let ⟨b, hb⟩ := hcore (w, 0)
      ⟨b.1, by simpa only [adelicUnitaryGroup.coe_infinitePart] using hb.1⟩⟩
  obtain ⟨c₂, b₂, h₂⟩ := (D.finiteSplitting.exists_eq_unipotent_iff_mulVec
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
    (MulEquiv.subgroupCongr unitaryGroupOf_one.symm (adelicUnitaryGroup.finitePart E s u))).2
    ⟨fun v ↦ by
      simpa only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart] using
        (hk (0, v)).2,
      fun w ↦ let ⟨b, hb⟩ := hcore (0, w)
      ⟨b.2, by
        simpa only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart] using hb.2⟩⟩
  refine ⟨(c₁, c₂), (b₁, b₂), Subtype.ext (Prod.ext ?_ ?_)⟩
  · simpa only [adelicUnipotent_fst, adelicUnitaryGroup.coe_infinitePart] using
      congrArg Subtype.val h₁
  · simpa only [adelicUnipotent_snd, MulEquiv.subgroupCongr_apply,
      adelicUnitaryGroup.coe_finitePart] using congrArg Subtype.val h₂

/-- **The Levi decomposition of the stabiliser of `k`**: if `g ∈ G(s)` maps the adelic frame `k`
to `k a`, that is `g (x⁻¹ k v) = x⁻¹ k (a v)` for all `v`, with `a ∈ GL_p(𝔸)`, and acts on the core
modulo `k` by `g₀`, then `g = n(c, b) m(a, g₀)` for some adelic `c` and `b`. -/
theorem exists_eq_adelicUnipotent_mul_adelicLevi {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} {g₀ : adelicUnitaryGroup E s₀}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v))
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b) :
    ∃ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
      (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
      g = D.adelicUnipotent hj c b * D.adelicLevi (a, g₀) := by
  -- `g m(a, g₀)⁻¹` fixes `k` and moves the core by vectors of `k`, so it is unipotent.
  set m := D.adelicLevi (a, g₀)
  have hmk (v) : m⁻¹ • D.kVec v = D.kVec (Prod.adelicMulVec
      (((a.1⁻¹ : GL p (InfiniteAdeleRing E)) : Matrix p p (InfiniteAdeleRing E)),
        ((a.2⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E])) v) := by
    rw [inv_smul_eq_iff, adelicLevi_smul_kVec]
    simp [Prod.adelicMulVec_apply, mulVec_mulVec]
  have hmcore (w) : m⁻¹ • D.coreVec w = D.coreVec (g₀⁻¹ • w) := by
    rw [inv_smul_eq_iff, adelicLevi_smul_coreVec, smul_inv_smul]
  obtain ⟨c, b, hu⟩ := (D.exists_eq_adelicUnipotent_iff hj (g * m⁻¹)).2
    ⟨fun v ↦ by simp [mul_smul, hmk, hk, Prod.adelicMulVec_apply, mulVec_mulVec],
      fun w ↦ (hcore (g₀⁻¹ • w)).imp fun b hb ↦ by rw [mul_smul, hmcore, hb, smul_inv_smul]⟩
  exact ⟨c, b, mul_inv_eq_iff_eq_mul.mp hu⟩

end IsotropicSplitting

end TauCeti
