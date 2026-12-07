/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Pullback
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.InnerProductSpace

/-!
# Pullback of weakly parameter-dependent symbols along diffeomorphisms

A diffeomorphism `κ` of `ℝⁿ` pulls a symbol `a(y, η)` back to
`κ^* a (x, ξ) = a(κ x, (Dκ(x)ᵀ)⁻¹ ξ)` (`TauCeti.Symbol.pullback`), the composition of `a` with the
map that `κ` induces on covectors. This file shows that the classes of weakly parameter-dependent
symbols of Grubb and Seeley (`TauCeti.WeakParameterSymbol`) are invariant under this change of
coordinates: for a symbol `a(x, ξ, r)` of frequency order `m` and anisotropy `d`, holomorphic in the
reciprocal spectral parameter `r ∈ R`, the pullback

`κ^* a (x, ξ, r) = a(κ x, (Dκ(x)ᵀ)⁻¹ ξ, r)`,

taken at each value of the parameter, is again of frequency order `m` and anisotropy `d`
(`TauCeti.WeakParameterSymbol.pullback`). Its `j`-th parameter derivative at `r` is the pullback of
the `j`-th parameter derivative of `a` (`TauCeti.WeakParameterSymbol.iteratedDerivSymbol_pullback`),
since the change of coordinates does not touch the parameter.

The content is the uniformity in the parameter. The symbol estimates of `a` hold with constants
independent of `r ∈ R`, and those of `κ^* a` must as well. This holds because the pullback of
ordinary symbols is continuous for the symbol topologies (`TauCeti.Symbol.continuous_pullback`): it
maps a family of symbols with uniformly bounded seminorms, a bounded set of the symbol class, to a
bounded set. The pullback commutes with the operations of the calculus: order inclusions, pointwise
composition and parameter-independent symbols, and it is functorial in `κ`.

## Main declarations

* `TauCeti.WeakParameterSymbol.pullback`: the pullback, a linear map of every class.
* `TauCeti.WeakParameterSymbol.coefficient_pullback`,
  `TauCeti.WeakParameterSymbol.toSymbol_pullback`,
  `TauCeti.WeakParameterSymbol.iteratedDerivSymbol_pullback`: its coefficient, its values and its
  parameter derivatives.
* `TauCeti.WeakParameterSymbol.pullback_comp`, `TauCeti.WeakParameterSymbol.pullback_inclusion`,
  `TauCeti.WeakParameterSymbol.pullback_ofSymbol`: compatibility with the calculus.
* `TauCeti.WeakParameterSymbol.pullback_refl`, `TauCeti.WeakParameterSymbol.pullback_trans`:
  functoriality.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), Definition 2.1 and §4.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.17.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {d m : ℝ}
  (κ : CoordinateSpace n ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ CoordinateSpace n)

/-- The pullbacks `κ^* (∂_r^j a(·, ·, r))` of the parameter derivatives of `a` have seminorms
bounded uniformly in `r ∈ R`: the derivatives form a bounded set of symbols, and the continuous
linear map `TauCeti.Symbol.pullbackCLM` maps bounded sets to bounded sets. -/
private theorem exists_seminorm_pullback_iteratedDerivSymbol_le
    (a : WeakParameterSymbol n R V W d m) (j : ℕ)
    (K : TopologicalSpace.Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C, ∀ r (hr : r ∈ R),
      Symbol.seminorm K α β (Symbol.pullback κ (a.iteratedDerivSymbol j hr)) ≤ C := by
  have hs : Bornology.IsVonNBounded ℂ (range fun r : R ↦ a.iteratedDerivSymbol j r.property) :=
    Symbol.withSeminorms.isVonNBounded_iff_seminorm_bounded.2 fun ⟨K', α', β'⟩ ↦ by
      obtain ⟨C, hC⟩ := a.bddAbove_seminorm_iteratedDerivSymbol j K' α' β'
      refine ⟨max C 0 + 1, by positivity, ?_⟩
      rintro _ ⟨r, rfl⟩
      rw [Symbol.seminormFamily_apply]
      exact (hC ⟨r, rfl⟩).trans_lt ((le_max_left C 0).trans_lt (lt_add_one _))
  obtain ⟨C, -, hC⟩ :=
    Symbol.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 (hs.image (Symbol.pullbackCLM κ))
      (K, α, β)
  exact ⟨C, fun r hr ↦ by simpa using (hC _ ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩).le⟩

/-- **The pullback of a weakly parameter-dependent symbol along a diffeomorphism** `κ` of `ℝⁿ`: the
symbol `(x, ξ, r) ↦ a(κ x, (Dκ(x)ᵀ)⁻¹ ξ, r)`, of the same frequency order and anisotropy. At each
value of the parameter it is the pullback `TauCeti.Symbol.pullback` of ordinary symbols
(`TauCeti.WeakParameterSymbol.toSymbol_pullback`), and so are its parameter derivatives
(`TauCeti.WeakParameterSymbol.iteratedDerivSymbol_pullback`). -/
def pullback : WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R V W d m where
  toFun a := ofIteratedDerivSymbol
    (fun p ↦ a.coefficient (κ p.1, ContinuousLinearMap.adjoint (fderiv ℝ κ.symm (κ p.1)) p.2))
    (fun _ ↦ a.contDiffOn_coefficient _) (fun _ ↦ a.coefficient_of_notMem _)
    (fun j _ hr ↦ Symbol.pullback κ (a.iteratedDerivSymbol j hr))
    (fun _ _ _ _ ↦ by simp) fun j K α β ↦
      exists_seminorm_pullback_iteratedDerivSymbol_le κ a j K α β
  map_add' _ _ := WeakParameterSymbol.ext (funext fun _ ↦ by simp)
  map_smul' _ _ := WeakParameterSymbol.ext (funext fun _ ↦ by simp)

variable {κ}

@[simp]
theorem coefficient_pullback (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (pullback κ a).coefficient p r =
      a.coefficient (κ p.1, ContinuousLinearMap.adjoint (fderiv ℝ κ.symm (κ p.1)) p.2) r := by
  simp [pullback]

/-- The `j`-th parameter derivative of the pullback is the pullback of the `j`-th parameter
derivative. -/
@[simp]
theorem iteratedDerivSymbol_pullback (a : WeakParameterSymbol n R V W d m) (j : ℕ) {r : ℂ}
    (hr : r ∈ R) :
    (pullback κ a).iteratedDerivSymbol j hr = Symbol.pullback κ (a.iteratedDerivSymbol j hr) :=
  Symbol.ext (funext fun p ↦ by
    rw [coefficient_iteratedDerivSymbol, Symbol.coefficient_pullback,
      coefficient_iteratedDerivSymbol, funext (coefficient_pullback a p)])

/-- The value of the pullback at a parameter is the pullback of the value. -/
@[simp]
theorem toSymbol_pullback (a : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R) :
    (pullback κ a).toSymbol hr = Symbol.pullback κ (a.toSymbol hr) :=
  Symbol.ext (funext fun _ ↦ by simp)

@[simp]
theorem pullback_inclusion {d' m' : ℝ} (hm : m ≤ m') (hd : d ≤ d')
    (a : WeakParameterSymbol n R V W d m) :
    pullback κ (inclusion hm hd a) = inclusion hm hd (pullback κ a) :=
  WeakParameterSymbol.ext (funext fun _ ↦ funext fun _ ↦ by simp)

/-- The pullback is multiplicative for the pointwise composition of symbols. -/
@[simp]
theorem pullback_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m' : ℝ}
    (b : WeakParameterSymbol n R W U d m') (a : WeakParameterSymbol n R V W d m) :
    pullback κ (b.comp a) = (pullback κ b).comp (pullback κ a) :=
  WeakParameterSymbol.ext (funext fun _ ↦ funext fun _ ↦ by simp)

/-- The pullback of a parameter-independent symbol is the pullback of ordinary symbols. -/
@[simp]
theorem pullback_ofSymbol (b : Symbol n V W m) :
    pullback κ (ofSymbol b : WeakParameterSymbol n R V W d m) = ofSymbol (Symbol.pullback κ b) :=
  WeakParameterSymbol.ext (funext fun p ↦ funext fun r ↦ by
    by_cases hr : r ∈ R
    · simp [hr]
    · simp [(ofSymbol (R := R) (d := d) (Symbol.pullback κ b)).coefficient_of_notMem p r hr,
        (ofSymbol (R := R) (d := d) b).coefficient_of_notMem _ r hr])

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem pullback_refl (a : WeakParameterSymbol n R V W d m) :
    pullback (Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n) ∞) a = a :=
  WeakParameterSymbol.ext (funext fun _ ↦ funext fun _ ↦ by
    simp [Diffeomorph.coe_refl, ContinuousLinearMap.adjoint_id])

/-- **Functoriality**: pulling back along `κ₂ ∘ κ₁` is pulling back along `κ₂`, then along `κ₁`. -/
@[simp]
theorem pullback_trans
    (κ₁ κ₂ : CoordinateSpace n ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯
      CoordinateSpace n) (a : WeakParameterSymbol n R V W d m) :
    pullback (κ₁.trans κ₂) a = pullback κ₁ (pullback κ₂ a) :=
  WeakParameterSymbol.ext (funext fun p ↦ funext fun r ↦ by
    rw [coefficient_pullback, Diffeomorph.adjoint_fderiv_trans_symm _ _ (by simp)]
    simp [Diffeomorph.coe_trans])

end WeakParameterSymbol

end TauCeti
