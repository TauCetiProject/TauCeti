/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Zero terms and slices along an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, with isotropic frames `k, l` of rank `p` and core `ι`. Let `θ`
be a bounded form on the space of data `𝒮(V)` invariant under the rational vectors of `V`, and
`θ₀` a theta functional of `V₀`. The **zero term** `ev_D : 𝒮(V) → 𝒮(V₀)` is the bounded map
determined by its theta values `θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`, the
integral running over `b ∈ 𝔸^p / E^p`. Its translates `f[x] = ev_D(ϱ(x⁻¹ l x) f)` along the frame
`l` are the **slices** of `f`.

## Main definitions

* `TauCeti.adelicMulVec`: the continuous additive map `u ↦ M u` of a pair of adelic matrices.
* `TauCeti.IsotropicSplitting.lVec`, `kVec`, `coreVec`: the adelic vectors `x⁻¹ l a`, `x⁻¹ k b`
  and `x⁻¹ ι x₀ w` of the splitting.
* `TauCeti.IsotropicSplitting.kMean`: the mean `ℓ_D` of `θ` along the frame `k`.
* `TauCeti.IsotropicSplitting.zeroTerm`: the zero term `ev_D`.
* `TauCeti.IsotropicSplitting.slice`: the slices `f ↦ f[x]`.
* `TauCeti.IsotropicSplitting.IsMixedLaw`: the transformation law of a family of slices under the
  Heisenberg operators of `l`, the core and `k`.

## Main results

* `TauCeti.IsotropicSplitting.adelicHeisenbergDatum_lVec_kVec` and its companions: the
  Heisenberg cocycle of `V` on the vectors of the splitting.
* `TauCeti.IsotropicSplitting.exists_zeroTerm`,
  `TauCeti.IsotropicSplitting.apply_dataHeisenbergRep_zeroTerm`,
  `TauCeti.IsotropicSplitting.existsUnique_zeroTerm`: the zero term exists, is unique, and has
  the stated theta values.
* `TauCeti.IsotropicSplitting.zeroTerm_dataHeisenbergRep_coreVec`,
  `TauCeti.IsotropicSplitting.zeroTerm_dataHeisenbergRep_kVec`: `ev_D` is equivariant along the
  core and invariant along `k`.
* `TauCeti.IsotropicSplitting.isMixedLaw_slice`: the slices satisfy the mixed law.

## References

Ported from `src/Lib/Weil/MixedModel/ZeroTerm.lean` (the zero term and the slices) and
`IsMixedLaw` in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source fixes `θ` to be the theta
functional of `V` and the measure to be the Haar probability measure; here `θ` is any lattice
invariant form and `μ` any finite measure, right-invariant where needed.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] {m n : Type*} [Fintype m]

/-- The adelic matrix `M = (M_∞, M_f)` acting on adelic vectors `𝔸^m = E_∞^m × 𝔸_f^m`
componentwise, `u ↦ (M_∞ u_∞, M_f u_f)`, as a continuous additive map. -/
def adelicMulVec (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) :
    ((m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) →ₜ+ ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) where
  toFun u := (M.1 *ᵥ u.1, M.2 *ᵥ u.2)
  map_zero' := by simp
  map_add' u v := by simp [mulVec_add]
  continuous_toFun := by fun_prop

@[simp]
theorem adelicMulVec_apply (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E])
    (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    adelicMulVec M u = (M.1 *ᵥ u.1, M.2 *ᵥ u.2) :=
  (rfl)

variable [IsCMField E] [Fintype n] [DecidableEq n]

/-- **Orthogonal adelic matrices**: if `N_∞* diag(s) M_∞ = 0` and `N_f* M_f = 0`, then
`β_s(M u, N v) = 1`. -/
theorem adelicHeisenbergDatum_adelicMulVec_eq_one {m' : Type*} [Fintype m'] (t : E)
    (ht : t ∈ skewAdjoint E) {s : n → ℤˣ} {M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]}
    {N : Matrix n m' (InfiniteAdeleRing E) × Matrix n m' 𝔸ᶠ[E]}
    (h₁ : N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1 = 0)
    (h₂ : N.2ᴴ * M.2 = 0) (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E]))
    (v : (m' → InfiniteAdeleRing E) × (m' → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (adelicMulVec M u) (adelicMulVec N v) = 1 := by
  have h_inf : star (N.1 *ᵥ v.1) ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
      (M.1 *ᵥ u.1) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h₁, zero_mulVec,
      dotProduct_zero]
  have h_fin : star (N.2 *ᵥ v.2) ⬝ᵥ (M.2 *ᵥ u.2) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h₂, zero_mulVec, dotProduct_zero]
  rw [adelicHeisenbergDatum_apply, adelicMulVec_apply, adelicMulVec_apply, h_inf, h_fin, mul_zero,
    mul_zero, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  simp

variable [DecidableEq m]

/-- **The adelic datum through adelic matrices**: if `N_∞* diag(s) M_∞ = diag(σ)` and
`N_f* M_f = 1`, then `β_s(M u, N v) = β_σ(u, v)`. -/
theorem adelicHeisenbergDatum_adelicMulVec (t : E) (ht : t ∈ skewAdjoint E) {s : n → ℤˣ}
    {σ : m → ℤˣ} {M N : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]}
    (h₁ : N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1 =
      diagonal fun i ↦ ((σ i : ℤ) : InfiniteAdeleRing E))
    (h₂ : N.2ᴴ * M.2 = 1) (u v : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (adelicMulVec M u) (adelicMulVec N v) =
      adelicHeisenbergDatum m t ht σ u v := by
  have h_inf : star (N.1 *ᵥ v.1) ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
      (M.1 *ᵥ u.1) = star v.1 ⬝ᵥ diagonal (fun i ↦ ((σ i : ℤ) : InfiniteAdeleRing E)) *ᵥ u.1 := by
    rw [← h₁, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have h_fin : star (N.2 *ᵥ v.2) ⬝ᵥ (M.2 *ᵥ u.2) = star v.2 ⬝ᵥ u.2 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h₂, one_mulVec]
  simp only [adelicHeisenbergDatum_apply, adelicMulVec_apply, h_inf, h_fin]

namespace IsotropicSplitting

variable {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### Vectors in the adelic frames -/

/-- The adelic vectors `x⁻¹ l a`, `a ∈ 𝔸^p`, along the adelic frame `l` of a splitting. -/
def lVec :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  adelicMulVec (D.infiniteSplitting.l, D.finiteSplitting.l)

/-- The adelic vectors `x⁻¹ k b`, `b ∈ 𝔸^p`, along the adelic frame `k` of a splitting. -/
def kVec :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  adelicMulVec (D.infiniteSplitting.k, D.finiteSplitting.k)

/-- The adelic vectors `x⁻¹ ι x₀ w` of the core, for adelic vectors `w` of `V₀`. -/
def coreVec :
    ((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  adelicMulVec (D.infiniteSplitting.ι, D.finiteSplitting.ι)

/-- The vector `x⁻¹ l a` is `(x_∞⁻¹ l a_∞, x_f⁻¹ l a_f)`. -/
theorem lVec_apply (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lVec a = (D.infiniteSplitting.l *ᵥ a.1, D.finiteSplitting.l *ᵥ a.2) :=
  (rfl)

/-- The vector `x⁻¹ k b` is `(x_∞⁻¹ k b_∞, x_f⁻¹ k b_f)`. -/
theorem kVec_apply (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kVec b = (D.infiniteSplitting.k *ᵥ b.1, D.finiteSplitting.k *ᵥ b.2) :=
  (rfl)

/-- The vector `x⁻¹ ι x₀ w` is `(x_∞⁻¹ ι x₀_∞ w_∞, x_f⁻¹ ι x₀_f w_f)`. -/
theorem coreVec_apply (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.coreVec w = (D.infiniteSplitting.ι *ᵥ w.1, D.finiteSplitting.ι *ᵥ w.2) :=
  (rfl)

variable (t : E) (ht : t ∈ skewAdjoint E)

/-- The adelic frame `k` is isotropic: `β_s(x⁻¹ k a, x⁻¹ k b) = 1`. -/
theorem adelicHeisenbergDatum_kVec_kVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.kVec a) (D.kVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.k, D.finiteSplitting.k))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    D.infiniteSplitting.gram_kk
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kk) a b

/-- The adelic frame `l` is isotropic: `β_s(x⁻¹ l a, x⁻¹ l b) = 1`. -/
theorem adelicHeisenbergDatum_lVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.lVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.l, D.finiteSplitting.l)) t ht
    D.infiniteSplitting.gram_ll
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ll) a b

/-- The core is orthogonal to the frame `k`: `β_s(x⁻¹ ι x₀ w, x⁻¹ k b) = 1`. -/
theorem adelicHeisenbergDatum_coreVec_kVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.kVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    D.infiniteSplitting.gram_kι
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kι) w b

/-- The frame `k` is orthogonal to the core: `β_s(x⁻¹ k b, x⁻¹ ι x₀ w) = 1`. -/
theorem adelicHeisenbergDatum_kVec_coreVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.kVec b) (D.coreVec w) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.k, D.finiteSplitting.k))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    D.infiniteSplitting.gram_ιk
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιk) b w

/-- The core is orthogonal to the frame `l`: `β_s(x⁻¹ ι x₀ w, x⁻¹ l a) = 1`. -/
theorem adelicHeisenbergDatum_coreVec_lVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.lVec a) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.l, D.finiteSplitting.l)) t ht
    D.infiniteSplitting.gram_lι
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_lι) w a

/-- The frame `l` is orthogonal to the core: `β_s(x⁻¹ l a, x⁻¹ ι x₀ w) = 1`. -/
theorem adelicHeisenbergDatum_lVec_coreVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.coreVec w) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    D.infiniteSplitting.gram_ιl
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιl) a w

/-- On the core the datum of `V` is that of `V₀`:
`β_s(x⁻¹ ι x₀ w, x⁻¹ ι x₀ w') = β_{s₀}(w, w')`. -/
theorem adelicHeisenbergDatum_coreVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (w' : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.coreVec w') =
      adelicHeisenbergDatum n₀ t ht s₀ w w' :=
  adelicHeisenbergDatum_adelicMulVec
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    (by simpa using D.infiniteSplitting.gram_ιι)
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιι) w w'

/-- The frames `l` and `k` are dual: `β_s(x⁻¹ l a, x⁻¹ k b) = β_1(a, b)`, the datum of the
standard signs on `𝔸^p`. -/
theorem adelicHeisenbergDatum_lVec_kVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.kVec b) = adelicHeisenbergDatum p t ht 1 a b :=
  adelicHeisenbergDatum_adelicMulVec
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    (by simpa using D.infiniteSplitting.gram_kl)
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kl) a b

/-- The frame `k` carries rational vectors to rational vectors: `x⁻¹ k γ = x⁻¹ (k γ)`. -/
theorem kVec_rationalVectors (γ : p → E) :
    D.kVec ((FramedHermitianSpace.standard E p).rationalVectors γ) =
      V.rationalVectors (D.k *ᵥ γ) := by
  have h {R : Type} [CommRing R] [Algebra E R] :
      D.k.map (algebraMap E R) *ᵥ (algebraMap E R ∘ γ) = algebraMap E R ∘ (D.k *ᵥ γ) :=
    funext fun i ↦ ((algebraMap E R).map_mulVec D.k γ i).symm
  rw [FramedHermitianSpace.rationalVectors_apply, FramedHermitianSpace.rationalVectors_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [kVec, adelicMulVec_apply, infiniteSplitting_k, finiteSplitting_k,
      FramedHermitianSpace.frame_standard, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one,
      one_mulVec, ← mulVec_mulVec, h, Matrix.coe_units_inv]

/-- The core carries rational vectors to rational vectors: `x⁻¹ ι x₀ (x₀⁻¹ γ) = x⁻¹ (ι γ)`. -/
theorem coreVec_rationalVectors (γ : n₀ → E) :
    D.coreVec (V₀.rationalVectors γ) = V.rationalVectors (D.ι *ᵥ γ) := by
  have h {R : Type} [CommRing R] [Algebra E R] :
      D.ι.map (algebraMap E R) *ᵥ (algebraMap E R ∘ γ) = algebraMap E R ∘ (D.ι *ᵥ γ) :=
    funext fun i ↦ ((algebraMap E R).map_mulVec D.ι γ i).symm
  have mulVec_units_inv_mulVec {R : Type} [CommRing R] (x : GL n₀ R) (v : n₀ → R) :
      (x : Matrix n₀ n₀ R) *ᵥ ((↑x⁻¹ : Matrix n₀ n₀ R) *ᵥ v) = v := by
    simp [mulVec_mulVec]
  rw [FramedHermitianSpace.rationalVectors_apply, FramedHermitianSpace.rationalVectors_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [coreVec, adelicMulVec_apply, infiniteSplitting_ι, finiteSplitting_ι,
      ← mulVec_mulVec, ← Matrix.coe_units_inv, h, mulVec_units_inv_mulVec]

end IsotropicSplitting

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}

/-! ### The mean along the frame `k` -/

/-- A form invariant under the rational vectors of `V` is invariant under the rational vectors
`x⁻¹ k γ`, `γ ∈ E^p`, of the frame `k`. -/
theorem apply_dataHeisenbergRep_kVec_of_mem
    (hθ : IsLatticeInvariant V.rationalVectors θ) :
    ∀ γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range, ∀ f,
      θ (W.dataHeisenbergRep s (D.kVec γ) f) = θ f := by
  rintro _ ⟨γ, rfl⟩ f
  rw [kVec_rationalVectors]
  simpa only [dataHeisenbergRep_eq] using hθ.apply_heisenbergRep _ f

/-! ### The zero term -/

variable (θ θ₀) in
open scoped Classical in
/-- The **zero term** `ev_D : 𝒮(V) → 𝒮(V₀)` of a splitting `D`, for forms `θ` on `𝒮(V)` and `θ₀`
on `𝒮(V₀)` and a measure `μ` on `𝔸^p / E^p`: the bounded map whose theta values
`θ₀(ϱ(y) ev_D f)` are the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` of the theta values of `f`
along the frame `k`. It exists and is unique for `E` containing primitive fourth and seventh roots
of unity, `θ` invariant under the rational vectors of `V`, `θ₀` a theta functional of `V₀` and
`μ` finite (`TauCeti.IsotropicSplitting.existsUnique_zeroTerm`); otherwise it is `0`. -/
def zeroTerm : W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  if h : ∃ L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ then
    h.choose
  else 0

/-! ### Slices and the mixed law -/

variable (θ θ₀) in
/-- The **slice** `f ↦ f[x] = ev_D(ϱ(x⁻¹ l x) f)` at `x ∈ 𝔸^p`, a bounded map `𝒮(V) → 𝒮(V₀)`. -/
def slice (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  D.zeroTerm W μ θ θ₀ ∘L W.dataHeisenbergRep s (D.lVec x)

/-- The slice at `x` is the zero term of the translate by `x⁻¹ l x`. -/
theorem slice_apply (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ x f = D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.lVec x) f) :=
  (rfl)

/-- The slice at `0` is the zero term. -/
@[simp]
theorem slice_zero : D.slice W μ θ θ₀ 0 = D.zeroTerm W μ θ θ₀ := by
  ext1 f
  rw [slice_apply, map_zero, HeisenbergDatum.Representation.zero_apply]

/-- A family `T_x : 𝒮(V) → 𝒮(V₀)`, `x ∈ 𝔸^p`, of bounded maps has the **mixed law** of the
splitting `D` if `T_x(ϱ(x⁻¹(l a + ι x₀ w + k b)) f) = ψ(½ j · b*(2x + a)) · ϱ(w) T_{x+a} f` for
all `a, b ∈ 𝔸^p`, adelic vectors `w` of `V₀` and `f`. The phase is the datum
`β_1(2x + a, b)` of the standard signs on `𝔸^p`, written with `2x + a = x + (x + a)`. -/
def IsMixedLaw (T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀) : Prop :=
  ∀ x a w b f, T x (W.dataHeisenbergRep s (D.lVec a + D.coreVec w + D.kVec b) f) =
    adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (x + (x + a)) b •
      W.dataHeisenbergRep s₀ w (T (x + a) f)

variable [IsFiniteMeasure μ]

/-- The **mean along the frame `k`** of a form `θ` invariant under the rational vectors of `V`:
the bounded form `ℓ_D(f) = ∫ θ(ϱ(x⁻¹ k b) f) dμ(b)` over `b ∈ 𝔸^p / E^p`, the integrand being
evaluated at a representative `b` of each class. -/
def kMean (hθ : IsLatticeInvariant V.rationalVectors θ) : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean μ (D.adelicHeisenbergDatum_kVec_kVec _ _)
    (D.apply_dataHeisenbergRep_kVec_of_mem W hθ)

variable (hθ : IsLatticeInvariant V.rationalVectors θ)

/-- The mean along the frame `k` is `ℓ_D(f) = ∫ θ(ϱ(x⁻¹ k b) f) dμ(b)`. -/
theorem kMean_apply (f : W.spaceOfData s) :
    D.kMean W μ hθ f = ∫ q, θ (W.dataHeisenbergRep s (D.kVec (Quotient.out q)) f) ∂μ :=
  HeisenbergDatum.Representation.isotropicMean_apply _ _ _ _ f

/-- The mean of the theta values of `f` along the frame `k`, read at `x⁻¹ ι x₀ y`, is the mean
along `k` of `ϱ(x⁻¹ ι x₀ y) f`. -/
theorem integral_apply_dataHeisenbergRep_coreVec_add_kVec (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ =
      D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec y) f) := by
  rw [kMean_apply]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_kVec_coreVec,
    one_smul, add_comm]

/-- The mean along the frame `k` is invariant under the rational vectors of the core:
`ℓ_D(ϱ(x⁻¹ ι γ) f) = ℓ_D(f)` for `γ ∈ E^{n₀}`. -/
theorem kMean_dataHeisenbergRep_coreVec_rationalVectors (γ : n₀ → E) (f : W.spaceOfData s) :
    D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec (V₀.rationalVectors γ)) f) =
      D.kMean W μ hθ f := by
  rw [kMean_apply, kMean_apply]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [HeisenbergDatum.Representation.apply_apply_comm, adelicHeisenbergDatum_kVec_coreVec,
    one_pow, one_smul, coreVec_rationalVectors]
  simpa only [dataHeisenbergRep_eq] using hθ.apply_heisenbergRep _ _

/-- For a right-invariant measure, the mean along the frame `k` is invariant along `k`:
`ℓ_D(ϱ(x⁻¹ k b) f) = ℓ_D(f)`. -/
theorem kMean_dataHeisenbergRep_kVec
    [MeasurableAdd (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)] [μ.IsAddRightInvariant]
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.kMean W μ hθ (W.dataHeisenbergRep s (D.kVec b) f) = D.kMean W μ hθ f :=
  HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ b f

omit [IsFiniteMeasure μ] in
/-- If `g ∈ G(s)` carries the coordinate vectors of `X` along `e : (p ⊕ p) ⊕ n₀ ≃ n` to the adelic
frames, `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) diag(X, 1) = g` with columns reordered by `e`, then it carries
the core coordinates `(0, w)` to `x⁻¹ ι x₀ w`. -/
theorem smul_adelicSplitEquiv_zero {g : adelicUnitaryGroup E s} {e : (p ⊕ p) ⊕ n₀ ≃ n}
    {X : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E) × Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]}
    (hg₁ : (adelicFrames V V₀ D).1 * fromBlocks X.1 0 0 1 =
      (g.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e)
    (hg₂ : (adelicFrames V V₀ D).2 * fromBlocks X.2 0 0 1 =
      (g.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    g • adelicSplitEquiv E e (0, w) = D.coreVec w := by
  have h₁ := congrArg (· *ᵥ Sum.elim (0 : p ⊕ p → InfiniteAdeleRing E) w.1) hg₁
  have h₂ := congrArg (· *ᵥ Sum.elim (0 : p ⊕ p → 𝔸ᶠ[E]) w.2) hg₂
  simp only [submatrix_mulVec_equiv, Function.comp_id,
    adelicFrames_fst_eq_fromCols_infiniteSplitting, adelicFrames_snd_eq_fromCols_finiteSplitting,
    ← mulVec_mulVec, fromBlocks_mulVec, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add] at h₁ h₂
  rw [adelicUnitaryGroup.smul_def, adelicSplitEquiv_apply]
  refine Prod.ext ?_ ?_
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.fst_zero, ← h₁, coreVec_apply]
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.snd_zero, ← h₂, coreVec_apply]

/-! ### Existence of the zero term -/

variable {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀]
  [MeasurableAdd (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)]
  [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ₀ in
/-- **The mean along `k` factors over products.** Let `g ∈ G(s)` carry the core coordinates
`(0, w)` of a splitting `e : n₁ ⊕ n₀ ≃ n` of the signs to `x⁻¹ ι x₀ w`. Then there is a bounded
form `c` on `𝒮(V₁)` with `ℓ_D(ω(g)(w ⊠ v)) = c(w) · θ₀(v)`. -/
theorem exists_kMean_dataWeilRep_boxProd_eq_mul {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    {s₁ : n₁ → ℤˣ} {e : n₁ ⊕ n₀ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₀) {g : adelicUnitaryGroup E s}
    (hg : ∀ w, g • adelicSplitEquiv E e (0, w) = D.coreVec w) :
    ∃ c : W.spaceOfData s₁ →L[ℂ] ℂ, ∀ w v,
      D.kMean W μ hθ (W.dataWeilRep s h₄ h₇ g (W.boxProd hs w v)) = c w * θ₀ v := by
  set ℓ := D.kMean W μ hθ
  set ω := W.dataWeilRep s h₄ h₇
  have h_prod (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) (w v) :
      ℓ (W.dataHeisenbergRep s (D.coreVec y) (ω g (W.boxProd hs w v))) =
        ℓ (ω g (W.boxProd hs w (W.dataHeisenbergRep s₀ y v))) := by
    rw [← hg, ← dataWeilRep_dataHeisenbergRep, ← boxProd_dataHeisenbergRep,
      HeisenbergDatum.Representation.zero_apply]
  -- For fixed `w`, `v ↦ ℓ (ω(g) (w ⊠ v))` is invariant, so it is a multiple of `θ₀`.
  have h_inv (w) : IsLatticeInvariant V₀.rationalVectors (ℓ ∘L ω g ∘L W.boxProd hs w) := by
    rw [isLatticeInvariant_iff]
    intro γ v
    have := h_prod (V₀.rationalVectors γ) w v
    rw [D.kMean_dataHeisenbergRep_coreVec_rationalVectors W μ hθ] at this
    simpa only [ContinuousLinearMap.comp_apply, dataHeisenbergRep_eq] using this.symm
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, θ₀ v₀ = 1 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hθ₀.ne_zero
    exact ⟨(θ₀ v)⁻¹ • v, by simp [inv_mul_cancel₀ hv]⟩
  refine ⟨ℓ ∘L ω g ∘L (W.boxProd hs).flip v₀, fun w v ↦ ?_⟩
  have h := hθ₀.eq_smul (W.isSelfDualLattice_rationalVectors V₀) (h_inv w)
  have h₁ := DFunLike.congr_fun h v
  have h₂ := DFunLike.congr_fun h v₀
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at h₁ h₂
  rw [hv₀, mul_one] at h₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [h₁, h₂]

include h₄ h₇ hθ hθ₀ in
/-- The zero term exists: there is a bounded map `L : 𝒮(V) → 𝒮(V₀)` whose theta values
`θ₀(ϱ(y) L f)` are the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`. -/
theorem exists_zeroTerm :
    ∃ L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ := by
  simp_rw [D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ]
  -- A point `g` adapted to `1` carries the coordinates of `H_p ⊕ V₀` to the adelic frames.
  obtain ⟨u, hu⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  obtain ⟨g, -, e, hs, hg₁, hg₂⟩ := D.exists_isAdapted
    (IsCMField.coe_star_mul_self_eq_neg_one hu) hε
    (u : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
    W.algebraMap_traceOne_mem_integralAdeles 1
  rw [adelicFramesAt_one_one] at hg₁ hg₂
  have hg := D.smul_adelicSplitEquiv_zero (X := (_, _)) hg₁ hg₂
  obtain ⟨c, hc⟩ := D.exists_kMean_dataWeilRep_boxProd_eq_mul W μ hθ h₄ h₇ hθ₀ hs hg
  set ω := W.dataWeilRep s h₄ h₇
  -- `T` acts as if it sent `ϱ(z) vac = ϱ(z₁) vac ⊠ ϱ(z₂) vac` to `c (ϱ(z₁) vac) · ϱ(z₂) vac`.
  let K (z : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) : W.spaceOfData s₀ :=
    c (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm z).1 (W.dataVacuum _)) •
      W.dataHeisenbergRep s₀ ((adelicSplitEquiv E e).symm z).2 (W.dataVacuum s₀)
  have hK : Continuous K :=
    (c.continuous.comp ((W.dataHeisenbergRep _).continuous_apply_apply
      (continuous_fst.comp (adelicSplitEquiv E e).symm.continuous) continuous_const)).smul
      ((W.dataHeisenbergRep s₀).continuous_apply_apply
        (continuous_snd.comp (adelicSplitEquiv E e).symm.continuous) continuous_const)
  have hK_bdd (z) : ‖K z‖ ≤ ‖c‖ * ‖W.dataVacuum (Sum.elim (1 : p → ℤˣ) (-1 : p → ℤˣ))‖ *
      ‖W.dataVacuum s₀‖ := by
    grw [norm_smul, c.le_opNorm]
    simp [HeisenbergDatum.Representation.norm_apply]
  obtain ⟨T, hT⟩ := ReproducingModel.exists_lift
    (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s) (μ := W.vacuumMeasure n)
    (e := W.adelicVacuum n) (X := W.spaceOfData s₀) (Y := ℂ) hK hK_bdd
  refine ⟨T ∘L ω g⁻¹, fun f y ↦ ?_⟩
  have h := hT ((θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ) ∘L W.dataHeisenbergRep s₀ y)
    (D.kMean W μ hθ ∘L W.dataHeisenbergRep s (D.coreVec y) ∘L ω g) (fun z ↦ ?_) (ω g⁻¹ f)
  · have hω : ω g (ω g⁻¹ f) = f := by
      have := DFunLike.congr_fun (map_mul ω g g⁻¹) f
      rw [mul_inv_cancel, map_one] at this
      exact this.symm
    simpa only [ContinuousLinearMap.comp_apply, hω] using h
  obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (adelicSplitEquiv E e).surjective z
  rw [← dataHeisenbergRep_eq, ← dataVacuum_eq]
  simp only [ContinuousLinearMap.comp_apply, K, ContinuousAddEquiv.symm_apply_apply, map_smul,
    smul_eq_mul]
  rw [← hg, ← dataWeilRep_dataHeisenbergRep, ← W.boxProd_dataVacuum hs,
    ← boxProd_dataHeisenbergRep, ← boxProd_dataHeisenbergRep,
    HeisenbergDatum.Representation.zero_apply, hc]

include h₄ h₇ hθ hθ₀

/-- The theta values of the zero term are the means of the theta values along the frame `k`:
`θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`. -/
theorem apply_dataHeisenbergRep_zeroTerm (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ := by
  have h := D.exists_zeroTerm W μ hθ h₄ h₇ hθ₀
  simp only [zeroTerm, h, ↓reduceDIte]
  exact h.choose_spec f y

/-- **The zero term is unique**: a bounded map with the theta values of
`TauCeti.IsotropicSplitting.apply_dataHeisenbergRep_zeroTerm` is the zero term. -/
theorem eq_zeroTerm {L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hL : ∀ f y, θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ) :
    L = D.zeroTerm W μ θ θ₀ := by
  ext1 f
  refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  simpa only [dataHeisenbergRep_eq] using
    (hL f y).trans (D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀ f y).symm

/-- **Existence and uniqueness of the zero term**: there is exactly one bounded linear map
`ev_D : 𝒮(V) → 𝒮(V₀)` whose theta values `θ₀(ϱ(y) ev_D f)` are the means
`∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` over `b ∈ 𝔸^p / E^p`. -/
theorem existsUnique_zeroTerm :
    ∃! L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ :=
  ⟨_, D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀,
    fun _ hL ↦ D.eq_zeroTerm W μ hθ h₄ h₇ hθ₀ hL⟩

/-- The theta values of the zero term are the mean `ℓ_D` of `θ` along the frame `k` at
`ϱ(x⁻¹ ι x₀ y) f`. -/
theorem apply_dataHeisenbergRep_zeroTerm_eq_kMean (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec y) f) := by
  rw [D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀,
    D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ]

/-- The zero term is equivariant along the core: `ev_D(ϱ(x⁻¹ ι x₀ w) f) = ϱ(w) ev_D f`. -/
theorem zeroTerm_dataHeisenbergRep_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.coreVec w) f) =
      W.dataHeisenbergRep s₀ w (D.zeroTerm W μ θ θ₀ f) := by
  refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  simp only [← dataHeisenbergRep_eq]
  rw [HeisenbergDatum.Representation.apply_apply, map_smul,
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    HeisenbergDatum.Representation.apply_apply, map_smul, map_add,
    adelicHeisenbergDatum_coreVec_coreVec]

/-- The zero term is invariant along the frame `k`: `ev_D(ϱ(x⁻¹ k b) f) = ev_D f`, for a
right-invariant measure `μ`. -/
theorem zeroTerm_dataHeisenbergRep_kVec
    [MeasurableAdd (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)] [μ.IsAddRightInvariant]
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.kVec b) f) = D.zeroTerm W μ θ θ₀ f := by
  refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  simp only [← dataHeisenbergRep_eq]
  rw [D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    HeisenbergDatum.Representation.apply_apply_comm, adelicHeisenbergDatum_coreVec_kVec, one_pow,
    one_smul, kMean_dataHeisenbergRep_kVec]

include h₄ h₇ hθ hθ₀ in
/-- **The slices have the mixed law**: for a right-invariant measure `μ`,
`(ϱ(x⁻¹(l a + ι x₀ w + k b)) f)[x] = ψ(½ j · b*(2x + a)) · ϱ(w) f[x + a]`. -/
theorem isMixedLaw_slice
    [MeasurableAdd (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)] [μ.IsAddRightInvariant] :
    D.IsMixedLaw W (D.slice W μ θ θ₀) := by
  intro x a w b f
  set ϱ := W.dataHeisenbergRep s
  set β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
  set β₁ := adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint (1 : p → ℤˣ)
  -- `ϱ(l x) ϱ(l a + ι w + k b) = β₁(x, b) β₁(x + a, b) ϱ(k b) ϱ(ι w) ϱ(l (x + a))`.
  have h_phase : β (D.lVec x) (D.lVec a + D.coreVec w + D.kVec b) = β₁ x b := by
    simp only [β, β₁, HeisenbergDatum.map_add_right, adelicHeisenbergDatum_lVec_lVec,
      adelicHeisenbergDatum_lVec_coreVec, adelicHeisenbergDatum_lVec_kVec, one_mul]
  have h_swap : β (D.kVec b) (D.lVec (x + a)) * β₁ (x + a) b = 1 := by
    rw [← D.adelicHeisenbergDatum_lVec_kVec (W.j / 2) W.half_j_mem_skewAdjoint (x + a) b,
      HeisenbergDatum.apply_mul_apply_swap]
  have h_op : ϱ (D.lVec x + (D.lVec a + D.coreVec w + D.kVec b)) f =
      β₁ (x + a) b • ϱ (D.kVec b) (ϱ (D.coreVec w) (ϱ (D.lVec (x + a)) f)) := by
    rw [ϱ.apply_apply (D.coreVec w) (D.lVec (x + a)), adelicHeisenbergDatum_coreVec_lVec, one_smul,
      ϱ.apply_apply (D.kVec b), HeisenbergDatum.map_add_right,
      adelicHeisenbergDatum_kVec_coreVec, one_mul, smul_smul, mul_comm, h_swap, one_smul, map_add]
    congr 2
    abel
  rw [slice_apply, slice_apply, HeisenbergDatum.Representation.apply_apply, h_phase, h_op,
    map_smul, map_smul, D.zeroTerm_dataHeisenbergRep_kVec W μ hθ h₄ h₇ hθ₀,
    D.zeroTerm_dataHeisenbergRep_coreVec W μ hθ h₄ h₇ hθ₀, smul_smul,
    ← HeisenbergDatum.map_add_left]

end IsotropicSplitting

end TauCeti
