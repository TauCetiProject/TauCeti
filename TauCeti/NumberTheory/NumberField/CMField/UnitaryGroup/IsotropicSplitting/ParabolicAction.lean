/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
import TauCeti.LinearAlgebra.Matrix.CoordinateSubspace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# Parabolic elements on the adelic vectors of an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, along `p`. The adelic Levi elements `m(a, g₀)` and the adelic
unipotent elements `n(c, b)` of `D` act on the adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and
`x⁻¹ ι x₀ w` of the splitting through the matrix identities of the adelic frames. Conversely, the
elements of `G(s)` that fix the adelic frame `k` and move the core only by vectors of `k` are
exactly the adelic unipotent elements, and an element mapping `k` to `k a` with core block `g₀`
is `n(c, b) m(a, g₀)`. When the frame `k` is the inclusion of the coordinate vectors `{i // p i}`,
these conditions on `g` follow from conditions on its rational coordinates `x g x⁻¹`.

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
* `TauCeti.IsotropicSplitting.adelicUnipotent_smul_lVec`: `n(c, ν)` moves `x⁻¹ l w` to
  `x⁻¹(l w - ι x₀ (c w) - k (½ (j⁻¹ (ν + ν*) + c* ε c) w))`.
* `TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_iff`: the adelic unipotent elements are
  the elements fixing every vector `x⁻¹ k v` and moving every core vector `x⁻¹ ι x₀ w` by a vector
  of `k`.
* `TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi`: an element mapping `k` to
  `k a` with core block `g₀` is `n(c, b) m(a, g₀)`.
* `TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_of_mul_k`: an element
  acting on the archimedean and finite adelic frames `k` by `a_∞` and `a_f` is `n(c, b) m(a, g₀)`.
* `TauCeti.IsotropicSplitting.mul_k_of_smul_kVec`: if `g` maps the adelic frame `k` to `k a`, then
  `g x⁻¹ k = x⁻¹ k a` in each component.
* `TauCeti.IsotropicSplitting.exists_mul_ι_of_smul_coreVec`: if `g` acts on the core modulo `k` by
  `g₀`, then `g x⁻¹ ι x₀ = x⁻¹ ι x₀ g₀ + x⁻¹ k B` in each component, for some matrix `B`.
* `TauCeti.IsotropicSplitting.smul_kVec_of_k_eq_submatrix_one`,
  `TauCeti.IsotropicSplitting.exists_smul_coreVec_eq_of_k_eq_submatrix_one`: if `k` is the
  inclusion of the coordinates `{i // p i}` and `x g x⁻¹` preserves their span, then `g` maps
  `x⁻¹ k` to `x⁻¹ k a`, with `a` the block of `x g x⁻¹` on `{i // p i}`; if moreover `x g x⁻¹`
  agrees with `ι (x₀ g₀ x₀⁻¹)` on the core modulo that span, `g` acts on the core modulo `k` by
  `g₀`.
* `IsotropicSplitting.inv_frame_snd_adelicUnipotent_mul_adelicLevi_smul_mul_fromCols_mul_fromBlocks`
  says that, at `g = n(c, b) m(m, g₀)`, the finite coordinates `(x g)⁻¹ (k | ι)` differ from the
  adelic frames `(x⁻¹ k | x⁻¹ ι x₀)` by a block triangular factor on the right.

## References

The action of the parabolic elements on the frames is used throughout
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The characterization of the unipotent
elements follows `New.Space.Splitting.exists_eq_radicalElement_iff` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of the same repository and commit.
The coordinate-frame lemmas are ported from `New.Seesaw.kAdelic_mul_submatrix` and
`New.Seesaw.actsOnFrame_submatrix_ratCoordMatrix` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
the same repository and commit. The frame at a parabolic element is ported from
`New.Exchange.coordMatrix_mul_fromBlocks_eq_fromCols` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the same repository and commit.
`exists_eq_adelicUnipotent_mul_adelicLevi_of_mul_k` plays the role of
`New.Space.Splitting.exists_eq_radicalElement_mul_levi` of the same repository and commit.
The repository is Copyright 2026 Anthropic, PBC.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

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

/-- The adelic unipotent element `n(c, ν)` moves the vector `x⁻¹ l w` of the frame `l` to
`x⁻¹(l w - ι x₀ (c w) - k (½ (j⁻¹ (ν + ν*) + c* ε c) w))`, where `ε` is `diag(s₀)` at the infinite
places and `1_{n₀}` at the finite places, with `j` and `½` read in the adeles. -/
@[simp]
theorem adelicUnipotent_smul_lVec (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (w : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj c ν • D.lVec w =
      D.lVec w - D.coreVec (c.adelicMulVec w) - D.kVec (Prod.adelicMulVec
        (⅟(2 : InfiniteAdeleRing E) • (algebraMap E (InfiniteAdeleRing E) (j⁻¹ : Eˣ) •
            (ν.1 + ν.1ᴴ) + c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c.1),
          ⅟(2 : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] (j⁻¹ : Eˣ) • (ν.2 + ν.2ᴴ) + c.2ᴴ * c.2)) w) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec]
  simp only [kVec_apply, lVec_apply, coreVec_apply, Prod.adelicMulVec_apply]
  have h₁ := D.infiniteSplitting.unipotent_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 ν.1
  have h₂ := D.finiteSplitting.unipotent_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 ν.2
  simp only [Units.coe_map_inv, MonoidHom.coe_ofClass, Matrix.mul_one] at h₁ h₂
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd, Prod.fst_sub, Prod.snd_sub,
      mulVec_mulVec, h₁, h₂, Matrix.sub_mulVec]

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
  obtain ⟨c, b, hu⟩ := (D.exists_eq_adelicUnipotent_iff hj (g * (D.adelicLevi (a, g₀))⁻¹)).2
    ⟨fun v ↦ by simp [mul_smul, ← map_inv, hk, Prod.adelicMulVec_apply, mulVec_mulVec],
      fun w ↦ (hcore (g₀⁻¹ • w)).imp fun b hb ↦ by
        rw [mul_smul, ← map_inv, adelicLevi_smul_coreVec, Prod.snd_inv, hb, smul_inv_smul]⟩
  exact ⟨c, b, mul_inv_eq_iff_eq_mul.mp hu⟩

/-! ### Componentwise frame identities of an element moving `k` -/

/-- If `g ∈ G(s)` maps the adelic frame `k` to `k a`, that is `g (x⁻¹ k v) = x⁻¹ k (a v)` for all
`v`, then in each component `g` maps the frame `x⁻¹ k` to `x⁻¹ k a`. -/
theorem mul_k_of_smul_kVec {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v)) :
    ((adelicUnitaryGroup.infinitePart E s g : GL n (InfiniteAdeleRing E)) : Matrix n n _) *
        D.infiniteSplitting.k = D.infiniteSplitting.k * (a.1 : Matrix p p _) ∧
      ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm
        (adelicUnitaryGroup.finitePart E s g) : GL n 𝔸ᶠ[E]) : Matrix n n _) *
          D.finiteSplitting.k = D.finiteSplitting.k * (a.2 : Matrix p p _) := by
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, Prod.adelicMulVec_apply,
    Prod.ext_iff] at hk
  exact ⟨mulVec_injective (funext fun v ↦ by
      simpa only [mulVec_mulVec, adelicUnitaryGroup.coe_infinitePart] using (hk (v, 0)).1),
    mulVec_injective (funext fun v ↦ by
      simpa only [mulVec_mulVec, MulEquiv.subgroupCongr_apply,
        adelicUnitaryGroup.coe_finitePart] using (hk (0, v)).2)⟩

/-- If `g ∈ G(s)` acts on the core modulo the adelic frame `k` by `g₀`, then in each component
`g` maps the core frame `x⁻¹ ι x₀` to `x⁻¹ ι x₀ g₀` plus a matrix in the frame `x⁻¹ k`. -/
theorem exists_mul_ι_of_smul_coreVec {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b) :
    (∃ B, ((adelicUnitaryGroup.infinitePart E s g : GL n (InfiniteAdeleRing E)) :
      Matrix n n _) * D.infiniteSplitting.ι = D.infiniteSplitting.ι *
        ((adelicUnitaryGroup.infinitePart E s₀ g₀ : GL n₀ (InfiniteAdeleRing E)) : Matrix n₀ n₀ _) +
          D.infiniteSplitting.k * B) ∧
    ∃ B, ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm
      (adelicUnitaryGroup.finitePart E s g) : GL n 𝔸ᶠ[E]) : Matrix n n _) * D.finiteSplitting.ι =
        D.finiteSplitting.ι * ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm
          (adelicUnitaryGroup.finitePart E s₀ g₀) : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ _) +
          D.finiteSplitting.k * B := by
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, coreVec_apply, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add] at hcore
  refine ⟨⟨D.infiniteSplitting.kCoord *
      (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) * D.infiniteSplitting.ι -
        D.infiniteSplitting.ι *
          ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).1 : Matrix n₀ n₀ _)),
      mulVec_injective (funext fun w ↦ ?_)⟩, ⟨D.finiteSplitting.kCoord *
      (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) * D.finiteSplitting.ι -
        D.finiteSplitting.ι *
          ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ _)),
      mulVec_injective (funext fun w ↦ ?_)⟩⟩
  · obtain ⟨b, hb, -⟩ := hcore (w, 0)
    simp only [adelicUnitaryGroup.coe_infinitePart, add_mulVec, sub_mulVec,
      ← mulVec_mulVec] at hb ⊢
    rw [hb, add_sub_cancel_left, mulVec_mulVec (M := D.infiniteSplitting.kCoord), kCoord_mul_k,
      one_mulVec]
  · obtain ⟨b, -, hb⟩ := hcore (0, w)
    simp only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart, add_mulVec,
      sub_mulVec, ← mulVec_mulVec] at hb ⊢
    rw [hb, add_sub_cancel_left, mulVec_mulVec (M := D.finiteSplitting.kCoord), kCoord_mul_k,
      one_mulVec]

/-! ### The frame of the isotropic space and the core at a parabolic element -/

/-- **The frame `(k | ι)` at a point of the parabolic subgroup.** For `g = n(c, b) m(m, g₀)`, the
finite coordinates `(x g)⁻¹ (k | ι)` of the frames `k` and `ι` in the moved space `V · g`, times the
block triangular matrix with rows `(m, c* g₀)` and `(0, x₀ g₀)`, are the finite adelic frames
`(x⁻¹ k | x⁻¹ ι x₀)`. So the two matrices differ by an invertible factor on the right. -/
theorem inv_frame_snd_adelicUnipotent_mul_adelicLevi_smul_mul_fromCols_mul_fromBlocks
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀) :
    (↑(MulOpposite.op (D.adelicUnipotent hj c b * D.adelicLevi (m, g₀)) • V).frame.2⁻¹ :
        Matrix n n 𝔸ᶠ[E]) * (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E]) *
      fromBlocks (m.2 : Matrix p p 𝔸ᶠ[E])
        (c.2ᴴ * ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ 𝔸ᶠ[E])) 0
        ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
          ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ 𝔸ᶠ[E])) =
      D.finiteSplitting.k.fromCols D.finiteSplitting.ι := by
  set g := D.adelicUnipotent hj c b * D.adelicLevi (m, g₀) with hg
  set γ := (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 with hγ
  -- `g` maps the span of the frames to itself, by the triangular matrix.
  have h_image : (γ : Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k.fromCols D.finiteSplitting.ι =
      (↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E]) *
        fromBlocks (m.2 : Matrix p p 𝔸ᶠ[E])
          (c.2ᴴ * ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ 𝔸ᶠ[E])) 0
          ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
            ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
    -- `γ` is the product of the finite components of `n(c, b)` and `m(m, g₀)`.
    have h_factor : (γ : Matrix n n 𝔸ᶠ[E]) =
        ((D.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 b.2 :
          GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          ((D.finiteSplitting.levi (m.2, MulEquiv.subgroupCongr unitaryGroupOf_one.symm
            (adelicUnitaryGroup.finitePart E s₀ g₀)) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
      rw [hγ, hg, Subgroup.coe_mul, Prod.snd_mul, adelicUnipotent_snd, adelicLevi_snd,
        Units.val_mul]
    have hk : (γ : Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k =
        D.finiteSplitting.k * (m.2 : Matrix p p 𝔸ᶠ[E]) := by
      rw [h_factor, Matrix.mul_assoc, levi_mul_k, ← Matrix.mul_assoc, unipotent_mul_k]
    have hι : (γ : Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.ι =
        (D.finiteSplitting.ι + D.finiteSplitting.k * c.2ᴴ) *
          ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ 𝔸ᶠ[E]) := by
      rw [h_factor, Matrix.mul_assoc, levi_mul_ι, ← Matrix.mul_assoc, unipotent_mul_ι,
        Matrix.mul_one, MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart]
    rw [mul_fromCols, hk, hι, fromCols_map, mul_fromCols, fromCols_mul_fromBlocks]
    simp only [finiteSplitting_k, finiteSplitting_ι, coe_units_inv, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_zero, add_zero]
    rw [add_comm]
  rw [FramedHermitianSpace.frame_smul, MulOpposite.unop_op, Prod.snd_mul, ← hγ, _root_.mul_inv_rev,
    Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]), ← h_image, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

end IsotropicSplitting

/-! ### Coordinate frames in rational coordinates -/

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀} {p : n → Prop}
  [DecidablePred p] (D : IsotropicSplitting V.gram V₀.gram {i // p i})

/-- Let the frame `k` of `D` be the coordinate vectors `{i // p i}`. If the rational coordinates
`x g x⁻¹` of `g` preserve the span of these vectors, at the infinite and at the finite places, then
`g` maps `x⁻¹ k v` to `x⁻¹ k (a v)`, with `a` the block of `x g x⁻¹` on `{i // p i}`. -/
theorem smul_kVec_of_k_eq_submatrix_one
    (hD : D.k = (1 : Matrix n n E).submatrix id Subtype.val)
    {g : adelicUnitaryGroup E s}
    (h_tri : ∀ i l, ¬p i → p l →
      (V.rationalCoords g).1 i l = 0 ∧ (V.rationalCoords g).2 i l = 0)
    (v : ({i // p i} → InfiniteAdeleRing E) × ({i // p i} → 𝔸ᶠ[E])) :
    g • D.kVec v = D.kVec (Prod.adelicMulVec
      ((V.rationalCoords g).1.submatrix Subtype.val Subtype.val,
        (V.rationalCoords g).2.submatrix Subtype.val Subtype.val) v) := by
  -- In each component, `G (x⁻¹ K) = (x⁻¹ K) (x G x⁻¹)₊` (`mul_inv_mul_submatrix_one_subtype`).
  simp only [FramedHermitianSpace.rationalCoords_fst, FramedHermitianSpace.rationalCoords_snd]
    at h_tri
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, Prod.adelicMulVec_apply,
    FramedHermitianSpace.rationalCoords_fst, FramedHermitianSpace.rationalCoords_snd,
    infiniteSplitting_k, finiteSplitting_k, hD, ← submatrix_map,
    Matrix.map_one _ (map_zero _) (map_one _), mulVec_mulVec]
  rw [mul_inv_mul_submatrix_one_subtype _ _ fun i l hi hl ↦ (h_tri i l hi hl).1,
    mul_inv_mul_submatrix_one_subtype _ _ fun i l hi hl ↦ (h_tri i l hi hl).2]

/-- Let the frame `k` of `D` be the coordinate vectors `{i // p i}`. If the rows outside `p` of
`(x g x⁻¹) ι - ι (x₀ g₀ x₀⁻¹)` vanish, at the infinite and at the finite places, then `g` acts on
the core modulo `k` by `g₀`: `g (x⁻¹ ι x₀ w) = x⁻¹ ι x₀ (g₀ w) + x⁻¹ k b` for some `b`. -/
theorem exists_smul_coreVec_eq_of_k_eq_submatrix_one
    (hD : D.k = (1 : Matrix n n E).submatrix id Subtype.val)
    {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (h_core : ∀ i j, ¬p i →
      ((V.rationalCoords g).1 * D.ι.map (algebraMap E (InfiniteAdeleRing E)) -
          D.ι.map (algebraMap E (InfiniteAdeleRing E)) * (V₀.rationalCoords g₀).1 :
          Matrix n n₀ (InfiniteAdeleRing E)) i j = 0 ∧
        ((V.rationalCoords g).2 * D.ι.map (algebraMap E 𝔸ᶠ[E]) -
          D.ι.map (algebraMap E 𝔸ᶠ[E]) * (V₀.rationalCoords g₀).2 : Matrix n n₀ 𝔸ᶠ[E]) i j = 0)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b := by
  -- In each component, `G (x⁻¹ ι x₀) = (x⁻¹ ι x₀) G₀ + (x⁻¹ K) (Δ₊ x₀)`
  -- (`mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul`); `b` collects the last terms.
  refine ⟨Prod.adelicMulVec
    ((((V.rationalCoords g).1 * D.ι.map (algebraMap E (InfiniteAdeleRing E)) -
        D.ι.map (algebraMap E _) * (V₀.rationalCoords g₀).1).submatrix Subtype.val id *
          (V₀.frame.1 : Matrix n₀ n₀ _)),
      (((V.rationalCoords g).2 * D.ι.map (algebraMap E 𝔸ᶠ[E]) -
        D.ι.map (algebraMap E _) * (V₀.rationalCoords g₀).2).submatrix Subtype.val id *
          (V₀.frame.2 : Matrix n₀ n₀ _))) w, ?_⟩
  simp only [FramedHermitianSpace.rationalCoords_fst, FramedHermitianSpace.rationalCoords_snd]
    at h_core
  simp only [adelicUnitaryGroup.smul_eq_mulVec, coreVec_apply, kVec_apply, Prod.adelicMulVec_apply,
    FramedHermitianSpace.rationalCoords_fst, FramedHermitianSpace.rationalCoords_snd,
    infiniteSplitting_ι, finiteSplitting_ι, infiniteSplitting_k, finiteSplitting_k, hD,
    ← submatrix_map, Matrix.map_one _ (map_zero _) (map_one _), mulVec_mulVec]
  rw [mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul _ _ _ _ _ fun i j hi ↦ (h_core i j hi).1,
    mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul _ _ _ _ _ fun i j hi ↦ (h_core i j hi).2]
  simp only [add_mulVec, ← mulVec_mulVec, Prod.mk_add_mk]

end IsotropicSplitting

/-! ### The Levi decomposition of an element moving the adelic frames -/

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)

/-- **The Levi decomposition of an adelic point moving `k`**: if `g ∈ G(s)` acts on the archimedean
and finite adelic frames `k` by `a_∞` and `a_f`, then `g = n(c, b) m(a, g₀)` for some adelic `c`,
`b` and some `g₀ ∈ G(s₀)`. -/
theorem exists_eq_adelicUnipotent_mul_adelicLevi_of_mul_k {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (h₁ : ((adelicUnitaryGroup.infinitePart E s g : GL n (InfiniteAdeleRing E)) :
      Matrix n n (InfiniteAdeleRing E)) * D.infiniteSplitting.k =
        D.infiniteSplitting.k * (a.1 : Matrix p p (InfiniteAdeleRing E)))
    (h₂ : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * (a.2 : Matrix p p 𝔸ᶠ[E])) :
    ∃ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
      (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀),
      g = D.adelicUnipotent hj c b * D.adelicLevi (a, g₀) := by
  obtain ⟨c₁, b₁, x₁, hx₁, hx₁a, -⟩ := D.infiniteSplitting.exists_eq_unipotent_mul_levi
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (adelicUnitaryGroup.infinitePart E s g) h₁
  obtain ⟨c₂, b₂, x₂, hx₂, hx₂a, -⟩ := D.finiteSplitting.exists_eq_unipotent_mul_levi
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
    (MulEquiv.subgroupCongr unitaryGroupOf_one.symm (adelicUnitaryGroup.finitePart E s g))
    (by rwa [MulEquiv.subgroupCongr_apply])
  obtain ⟨⟨a₁, x₁₀⟩, rfl⟩ : ∃ y, y = x₁ := ⟨_, rfl⟩
  obtain ⟨⟨a₂, x₂₀⟩, rfl⟩ : ∃ y, y = x₂ := ⟨_, rfl⟩
  obtain rfl : a₁ = a.1 := Units.ext hx₁a
  obtain rfl : a₂ = a.2 := Units.ext hx₂a
  set g₀ : adelicUnitaryGroup E s₀ := (adelicUnitaryGroup.prodEquiv E s₀).symm
    (x₁₀, (MulEquiv.subgroupCongr unitaryGroupOf_one.symm).symm x₂₀)
  refine ⟨(c₁, c₂), (b₁, b₂), g₀, Subtype.ext (Prod.ext ?_ ?_)⟩
  · have h := congrArg Subtype.val hx₁
    rw [Subgroup.coe_mul, Prod.fst_mul, adelicUnipotent_fst, adelicLevi_fst,
      adelicUnitaryGroup.infinitePart_prodEquiv_symm]
    simpa only [adelicUnitaryGroup.coe_infinitePart, Subgroup.coe_mul] using h
  · have h := congrArg Subtype.val hx₂
    rw [Subgroup.coe_mul, Prod.snd_mul, adelicUnipotent_snd, adelicLevi_snd,
      adelicUnitaryGroup.finitePart_prodEquiv_symm, MulEquiv.apply_symm_apply]
    simpa only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart,
      Subgroup.coe_mul] using h

end IsotropicSplitting

end TauCeti
