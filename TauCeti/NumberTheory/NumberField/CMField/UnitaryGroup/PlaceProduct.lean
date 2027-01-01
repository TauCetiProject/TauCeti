/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Pi

/-!
# The adelic unitary group as a product over the places

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G_∞(s) = U(diag s)(E_∞)` the archimedean
adelic unitary group (`TauCeti.infiniteAdelicUnitaryGroup`), `G_f = U(1_n)(𝔸_f)` the finite one
(`TauCeti.finiteAdelicUnitaryGroup`) and `G(s) = G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup`).

Every infinite place `w` of `E` is complex, and reading the component at `w` of an infinite adele
in `ℂ` through the embedding of `w` (`TauCeti.infiniteAdeleToComplex`) turns the conjugation of
`E_∞` into complex conjugation. So `g ↦ (g_w)_w` is an isomorphism of topological groups from
`G_∞(s)` onto the product over the infinite places of the complex unitary groups
`U(diag s) ≅ U(p, q)` (`TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`), and `g ↦ (g_∞, g_f)` is
one from `G(s)` onto `G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup.prodEquiv`).

These isomorphisms carry product Haar measures to `G_∞(s)` and `G(s)`. Countability instances make
those products well behaved. Every Haar measure on a σ-compact group is σ-finite
(`MeasureTheory.Measure.IsHaarMeasure.sigmaFinite`), as Fubini and Tonelli for the products need,
and on a product of second countable spaces the Borel σ-algebra is the product σ-algebra, so
multiplication on the products is measurable. `G_∞(s)` and `U(diag s)(ℂ)` are second countable
and σ-compact by the instances `Matrix.unitaryGroupOf.instSecondCountableTopology` and
`Matrix.unitaryGroupOf.instSigmaCompactSpace`. `G_f` is second countable and locally compact,
hence σ-compact, and `G(s)` is second countable with measurable multiplication, by instances in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar`.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.proj s w`: the component `G_∞(s) → U(diag s)(ℂ)` at `w`, and
  `TauCeti.infiniteAdelicUnitaryGroup.ofPlaces s`: the element with prescribed components.
* `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv E s`: `G_∞(s) ≃ ∏_w U(diag s)(ℂ)`.
* `TauCeti.CMType.unitaryAt Φ w s`: the component `G_∞(s) → U(diag s)(ℂ)` at `w` read through the
  embedding `Φ_w` of a CM type `Φ` above `w` (`TauCeti.CMType.infiniteAdeleToComplex`), which is
  continuous (`TauCeti.CMType.continuous_unitaryAt`), with inverse constructor
  `TauCeti.CMType.ofPlaces Φ s` and isomorphism `TauCeti.CMType.placeEquiv Φ s`.
* `TauCeti.adelicUnitaryGroup.prodEquiv E s`: `G(s) ≃ G_∞(s) × G_f`.
* `TauCeti.infiniteAdelicUnitaryGroup.size`: the size `∏_w ‖x_w‖` of `x ∈ G_∞(s)`, the product
  over the infinite places of the operator norms of the components.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.ext_proj`: elements of `G_∞(s)` with the same components at
  every infinite place are equal.
* `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv_negEquiv`: the components of `x⁻` are those of
  `x`.
* `TauCeti.adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart`: the complex matrix of
  `g ∈ G(s)` at `w` is the matrix of the component at `w` of `g_∞`.
* `TauCeti.infiniteAdelicUnitaryGroup.one_le_norm_proj`,
  `TauCeti.adelicUnitaryGroup.one_le_norm_archMatrixAt`: for `ι` nonempty, the components have
  operator norm at least one.
* `TauCeti.adelicUnitaryGroup.isCompact_setOf_finitePart_mem_and_norm_archMatrixAt_le`: the points
  of `G(s)` with finite component in a compact set and bounded complex matrices form a compact set.
* `TauCeti.infiniteAdelicUnitaryGroup.one_le_size`, `continuous_size`, `size_one`, `size_mul_le`,
  `size_inv`: the size is continuous, at least one, submultiplicative and invariant under
  inversion.
* `TauCeti.infiniteAdelicUnitaryGroup.hasBasis_nhds_one_norm_proj_sub_one_le`: the boxes
  `{u | ∀ w, ‖u_w - 1‖ ≤ δ}`, `δ > 0`, form a basis of neighbourhoods of `1` in `G_∞(s)`.
* `TauCeti.infiniteAdelicUnitaryGroup.norm_proj_conj_sub_one_le`:
  `‖(z⁻¹ x z)_w - 1‖ ≤ ‖z‖ ^ 2 ‖x_w - 1‖`, with `‖z‖` the size.
* `TauCeti.CMType.norm_unitaryAt`, `TauCeti.CMType.size_eq_prod_norm_unitaryAt`: a component read
  through `Φ_w` has the operator norm of the component read through the embedding of `w`, so the
  size is also the product of the operator norms of the components read through `Φ`.

## Provenance

Ported from `New.GInf` and `New.G` in `src/Lib/Adelic/Unitary/Defs.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where `G_∞(s)` is by definition the product over the
infinite places of the complex unitary groups and `G(s)` is the product type `G_∞(s) × G_f`. Here
they are `TauCeti.infiniteAdelicUnitaryGroup` and `TauCeti.adelicUnitaryGroup`, subgroups of
`GL_n(E_∞)` and `GL_n(E_∞) × GL_n(𝔸_f)`, and the isomorphisms identify them with those products.
The size and `one_le_size` follow the inline size and `New.le_prod_opNorm` in
`grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` of grh-lean at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). `norm_proj_conj_sub_one_le` is `New.dist_conj_one_le`
in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, stated at each place. `TauCeti.CMType.size_eq_prod_norm_unitaryAt` is a step of
`New.isCuspKernel_typeKernel` in `src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` of the same
repository and commit, where the components are read through a fixed CM type.
-/

public section

noncomputable section

open NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

/-! ### `G_∞(s)` as a product over the infinite places -/

namespace infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

variable (s) in
/-- The base change `G_∞(s) → U(diag s)(ℂ)` along a ring homomorphism `ψ : E_∞ → ℂ` commuting
with the conjugations: `unitaryGroupOf.map` along `ψ`, whose target `U((diag s).map ψ)(ℂ)` is
`U(diag s)(ℂ)`. Both `proj s w` and `TauCeti.CMType.unitaryAt Φ w s` are of this form. -/
private def projAlong (ψ : InfiniteAdeleRing E →+* ℂ) (hψ : ∀ a, ψ (star a) = star (ψ a)) :
    infiniteAdelicUnitaryGroup E s →* unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) :=
  (MulEquiv.subgroupCongr (by simp only [diagonal_map (map_zero _), map_intCast])).toMonoidHom.comp
    (unitaryGroupOf.map hψ)

/-- The matrix of the base change along `ψ` is the matrix of `g` with the entries read through
`ψ`. -/
private theorem coe_projAlong (ψ : InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ a, ψ (star a) = star (ψ a)) (g : infiniteAdelicUnitaryGroup E s) :
    ((projAlong s ψ hψ g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _).map ψ := by
  simp [projAlong]

/-- The base change along a continuous `ψ` is continuous. -/
private theorem continuous_projAlong {ψ : InfiniteAdeleRing E →+* ℂ}
    (hψ : ∀ a, ψ (star a) = star (ψ a)) (hc : Continuous ψ) :
    Continuous (projAlong (ι := ι) s ψ hψ) :=
  (unitaryGroupOf.isClosedEmbedding_val (isUnit_diagonal_intCast_units s)).continuous_iff.2 <| by
    simpa only [Function.comp_def, coe_projAlong] using unitaryGroupOf.continuous_val.matrix_map hc

/-- A homeomorphism `e : E_∞ ≃ₜ ∏_w ℂ` whose components are ring homomorphisms `ψ w`, as a ring
isomorphism. -/
private def ringEquivAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w) :
    InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ) where
  __ := e.toEquiv
  map_mul' a b := funext fun w ↦ by simp [← he]
  map_add' a b := funext fun w ↦ by simp [← he]

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- As a function, `ringEquivAlong` is `e`. -/
private theorem coe_ringEquivAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w) :
    ⇑(ringEquivAlong ψ e he) = e :=
  rfl

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- As a function, the inverse of `ringEquivAlong` is `e.symm`. -/
private theorem coe_ringEquivAlong_symm (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w) :
    ⇑(ringEquivAlong ψ e he).symm = e.symm :=
  rfl

variable (s) in
/-- The topological group isomorphism `G_∞(s) ≃ₜ* ∏_w U(diag s)(ℂ)` induced by a family of
star-compatible place maps `ψ` agreeing with a homeomorphism `e : E_∞ ≃ₜ ∏_w ℂ`:
`Matrix.unitaryGroupOf.piContinuousMulEquiv` for the ring isomorphism `e`. -/
private def placeEquivAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w) :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      (InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  unitaryGroupOf.piContinuousMulEquiv (ringEquivAlong ψ e he)
    (by simpa only [coe_ringEquivAlong] using e.continuous)
    (by simpa only [coe_ringEquivAlong_symm] using e.symm.continuous)
    (fun a w ↦ by simp only [coe_ringEquivAlong, ← he, hψ])
    fun w ↦ by
      simp only [coe_ringEquivAlong, ← he]
      rw [diagonal_map (map_zero _)]
      simp only [map_intCast]

/-- The component of `placeEquivAlong` at `w` is the base change along `ψ w`. -/
private theorem placeEquivAlong_apply (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w)
    (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    placeEquivAlong s ψ hψ e he g w = projAlong s (ψ w) (hψ w) g :=
  unitaryGroupOf.ext <| Matrix.ext fun i j ↦ by
    rw [placeEquivAlong, unitaryGroupOf.coe_piContinuousMulEquiv, unitaryGroupOf.coe_piEquiv_apply,
      coe_projAlong, Matrix.map_apply, he, coe_ringEquivAlong]

/-- Elements of `G_∞(s)` with the same components under `projAlong` at every place are equal. -/
private theorem ext_projAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w)
    {g h : infiniteAdelicUnitaryGroup E s}
    (hgh : ∀ w, projAlong s (ψ w) (hψ w) g = projAlong s (ψ w) (hψ w) h) : g = h :=
  (placeEquivAlong s ψ hψ e he).injective <| funext fun w ↦ by
    simpa only [placeEquivAlong_apply] using hgh w

variable (s) in
/-- The element of `G_∞(s)` with prescribed components read through `e : E_∞ ≃ₜ ∏_w ℂ`: the
inverse of `placeEquivAlong`. -/
private def ofPlacesAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    infiniteAdelicUnitaryGroup E s :=
  (placeEquivAlong s ψ hψ e he).symm p

/-- The matrix of `ofPlacesAlong` is built entrywise via `e.symm`. -/
private theorem coe_ofPlacesAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    ((ofPlacesAlong s ψ hψ e he p : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _) =
      Matrix.of fun i j ↦ e.symm fun w ↦ ((p w : GL ι ℂ) : Matrix ι ι ℂ) i j :=
  Matrix.ext fun i j ↦ by
    rw [ofPlacesAlong, placeEquivAlong, unitaryGroupOf.coe_piContinuousMulEquiv_symm,
      unitaryGroupOf.coe_piEquiv_symm_apply, coe_ringEquivAlong_symm, Matrix.of_apply]

/-- Reading `ofPlacesAlong` through `projAlong` at `w` recovers `p w`. -/
private theorem projAlong_ofPlacesAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))
    (w : InfinitePlace E) :
    projAlong s (ψ w) (hψ w) (ofPlacesAlong s ψ hψ e he p) = p w := by
  rw [← placeEquivAlong_apply ψ hψ e he, ofPlacesAlong, ContinuousMulEquiv.apply_symm_apply]

/-- Reconstructing `g` from its `projAlong` components recovers `g`. -/
private theorem ofPlacesAlong_projAlong (ψ : InfinitePlace E → InfiniteAdeleRing E →+* ℂ)
    (hψ : ∀ w a, ψ w (star a) = star (ψ w a))
    (e : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ)) (he : ∀ w a, ψ w a = e a w)
    (g : infiniteAdelicUnitaryGroup E s) :
    ofPlacesAlong s ψ hψ e he (fun w ↦ projAlong s (ψ w) (hψ w) g) = g :=
  ext_projAlong ψ hψ e he fun w ↦ projAlong_ofPlacesAlong ψ hψ e he _ w

variable (s) in
/-- The component `G_∞(s) → U(diag s)(ℂ)` at an infinite place `w`, read in `ℂ` through the
embedding of `w`: the base change `unitaryGroupOf.map` along `infiniteAdeleToComplex E w`, whose
target `U((diag s).map _)(ℂ)` is `U(diag s)(ℂ)`. -/
def proj (w : InfinitePlace E) :
    infiniteAdelicUnitaryGroup E s →* unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) :=
  projAlong s _ (infiniteAdeleToComplex_star w)

/-- The matrix of the component of `g ∈ G_∞(s)` at `w` is the matrix of `g` read in `ℂ` at `w`. -/
@[simp]
theorem coe_proj (w : InfinitePlace E) (g : infiniteAdelicUnitaryGroup E s) :
    ((proj s w g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _).map (infiniteAdeleToComplex E w) :=
  coe_projAlong _ _ g

/-- The component `G_∞(s) → U(diag s)(ℂ)` at an infinite place is continuous. -/
theorem continuous_proj (w : InfinitePlace E) : Continuous (proj (E := E) s w) :=
  continuous_projAlong _ (continuous_infiniteAdeleToComplex w)

open scoped Matrix.Norms.L2Operator in
/-- For `ι` nonempty, the component at `w` of `g ∈ G_∞(s)` has operator norm at least one,
regardless of the signs `s`. -/
theorem one_le_norm_proj [Nonempty ι] (w : InfinitePlace E) (g : infiniteAdelicUnitaryGroup E s) :
    1 ≤ ‖((proj s w g : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
  one_le_norm_val_of_mem_unitaryGroupOf (diagonal_intCast_units_mem_unitary s) (proj s w g).property

omit [Algebra.IsIntegral ℚ E] in
private theorem infiniteAdeleToComplex_eq_homeomorphPi (w : InfinitePlace E)
    (a : InfiniteAdeleRing E) :
    infiniteAdeleToComplex E w a = infiniteAdeleHomeomorphPi E a w :=
  (infiniteAdeleToComplex_apply w a).trans (infiniteAdeleHomeomorphPi_apply a w).symm

/-- Elements of `G_∞(s)` with the same components at every infinite place are equal. -/
theorem ext_proj {g h : infiniteAdelicUnitaryGroup E s} (hgh : ∀ w, proj s w g = proj s w h) :
    g = h :=
  ext_projAlong _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi hgh

variable (s) in
/-- The element of `G_∞(s)` with prescribed components `p w ∈ U(diag s)(ℂ)` at the infinite places
`w`. -/
def ofPlaces (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    infiniteAdelicUnitaryGroup E s :=
  ofPlacesAlong s _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi p

/-- The matrix of `ofPlaces s p` has, at every infinite place `w`, the entries of `p w`. -/
@[simp]
theorem coe_ofPlaces (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    ((ofPlaces s p : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _) =
      Matrix.of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦
        ((p w : GL ι ℂ) : Matrix ι ι ℂ) i j :=
  coe_ofPlacesAlong _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi p

/-- The component at `w` of the element with components `p` is `p w`. -/
@[simp]
theorem proj_ofPlaces (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))
    (w : InfinitePlace E) : proj s w (ofPlaces s p) = p w :=
  projAlong_ofPlacesAlong _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi p w

/-- The element with the components of `g` at the infinite places is `g`. -/
@[simp]
theorem ofPlaces_proj (g : infiniteAdelicUnitaryGroup E s) :
    ofPlaces s (fun w ↦ proj s w g) = g :=
  ofPlacesAlong_projAlong _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi g

variable (E s) in
/-- **`G_∞(s)` is the product of the complex unitary groups over the infinite places**: the
components read in `ℂ`, `g ↦ (g_w)_w`, form an isomorphism of topological groups
`G_∞(s) ≃ ∏_w U(diag s)(ℂ)`. -/
def placeEquiv : infiniteAdelicUnitaryGroup E s ≃ₜ*
    (InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  placeEquivAlong s _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi

/-- The component of `placeEquiv E s g` at `w` is the component of `g` at `w`. -/
@[simp]
theorem placeEquiv_apply (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    placeEquiv E s g w = proj s w g :=
  placeEquivAlong_apply _ infiniteAdeleToComplex_star (infiniteAdeleHomeomorphPi E)
    infiniteAdeleToComplex_eq_homeomorphPi g w

/-- The inverse of `placeEquiv E s` is `ofPlaces s`. -/
@[simp]
theorem placeEquiv_symm_apply
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    (placeEquiv E s).symm p = ofPlaces s p :=
  (rfl)

/-- The components of `x⁻` are those of `x`, read in `U(diag(-s)) = U(diag s)`. -/
theorem placeEquiv_negEquiv (g : infiniteAdelicUnitaryGroup E s) :
    placeEquiv E (-s) (negEquiv E s g) = fun w ↦ MulEquiv.subgroupCongr (by
      simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg, ← diagonal_neg, unitaryGroupOf_neg])
      (placeEquiv E s g w) := by
  funext w
  ext : 2
  simp [coe_proj]

end infiniteAdelicUnitaryGroup

/-! ### The components of `G_∞(s)` read through a CM type -/

namespace CMType

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι] (Φ : CMType E)

/-- The component `G_∞(s) → U(diag s)(ℂ)` at an infinite place `w`, read in `ℂ` through the
embedding `Φ_w` of the CM type `Φ` above `w`: the base change `unitaryGroupOf.map` along
`Φ.infiniteAdeleToComplex w`. It differs from `TauCeti.infiniteAdelicUnitaryGroup.proj s w`, which
reads the component through the embedding attached to `w`, by complex conjugation of the entries
when that embedding is not in `Φ`. -/
def unitaryAt (w : InfinitePlace E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) :=
  infiniteAdelicUnitaryGroup.projAlong s _ (Φ.infiniteAdeleToComplex_star w)

/-- The matrix of `Φ.unitaryAt w s g` is that of `g` with the entries read through `Φ_w`. -/
@[simp]
theorem coe_unitaryAt (w : InfinitePlace E) (s : ι → ℤˣ) (g : infiniteAdelicUnitaryGroup E s) :
    ((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _).map (Φ.infiniteAdeleToComplex w) :=
  infiniteAdelicUnitaryGroup.coe_projAlong _ _ g

/-- The determinant of `Φ.unitaryAt w s g` is that of `g` read through `Φ_w`. -/
theorem val_det_unitaryAt (w : InfinitePlace E) (s : ι → ℤˣ) (g : infiniteAdelicUnitaryGroup E s) :
    (GeneralLinearGroup.det (Φ.unitaryAt w s g : GL ι ℂ) : ℂ) =
      Φ.infiniteAdeleToComplex w (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E))) := by
  simp only [GeneralLinearGroup.val_det_apply, coe_unitaryAt, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- The component `G_∞(s) → U(diag s)(ℂ)` at `w` read through `Φ_w` is continuous. -/
@[fun_prop]
theorem continuous_unitaryAt (w : InfinitePlace E) (s : ι → ℤˣ) :
    Continuous (Φ.unitaryAt w s) :=
  infiniteAdelicUnitaryGroup.continuous_projAlong _ (Φ.continuous_infiniteAdeleToComplex w)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
private theorem infiniteAdeleToComplex_eq_homeomorphPi (w : InfinitePlace E)
    (a : InfiniteAdeleRing E) :
    Φ.infiniteAdeleToComplex w a = Φ.infiniteAdeleHomeomorphPi a w :=
  (Φ.infiniteAdeleHomeomorphPi_apply a w).symm

/-- Elements of `G_∞(s)` with the same `Φ`-components at every infinite place are equal. -/
theorem ext_unitaryAt {s : ι → ℤˣ} {g h : infiniteAdelicUnitaryGroup E s}
    (hgh : ∀ w, Φ.unitaryAt w s g = Φ.unitaryAt w s h) : g = h :=
  unitaryGroupOf.ext <| Φ.ext_map_infiniteAdeleToComplex fun w ↦ by
    rw [← Φ.coe_unitaryAt w s, ← Φ.coe_unitaryAt w s, hgh]

/-- The element of `G_∞(s)` with prescribed components `p w ∈ U(diag s)(ℂ)` at the infinite places
`w`, read through the CM type `Φ`. -/
def ofPlaces (s : ι → ℤˣ)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    infiniteAdelicUnitaryGroup E s :=
  infiniteAdelicUnitaryGroup.ofPlacesAlong s _ Φ.infiniteAdeleToComplex_star
    Φ.infiniteAdeleHomeomorphPi Φ.infiniteAdeleToComplex_eq_homeomorphPi p

/-- The matrix of `Φ.ofPlaces s p` has, at every infinite place `w`, the entries of `p w` read
through `Φ.infiniteAdeleHomeomorphPi.symm`. -/
@[simp]
theorem coe_ofPlaces (s : ι → ℤˣ)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    ((Φ.ofPlaces s p : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _) =
      Matrix.of fun i j ↦ Φ.infiniteAdeleHomeomorphPi.symm fun w ↦
        ((p w : GL ι ℂ) : Matrix ι ι ℂ) i j :=
  infiniteAdelicUnitaryGroup.coe_ofPlacesAlong _ Φ.infiniteAdeleToComplex_star
    Φ.infiniteAdeleHomeomorphPi Φ.infiniteAdeleToComplex_eq_homeomorphPi p

/-- The `Φ`-component at `w` of `Φ.ofPlaces s p` is `p w`. -/
@[simp]
theorem unitaryAt_ofPlaces (w : InfinitePlace E) (s : ι → ℤˣ)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    Φ.unitaryAt w s (Φ.ofPlaces s p) = p w :=
  infiniteAdelicUnitaryGroup.projAlong_ofPlacesAlong _ Φ.infiniteAdeleToComplex_star
    Φ.infiniteAdeleHomeomorphPi Φ.infiniteAdeleToComplex_eq_homeomorphPi p w

/-- Reconstructing `g` from its `Φ`-components at the infinite places recovers `g`. -/
@[simp]
theorem ofPlaces_unitaryAt {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    Φ.ofPlaces s (fun w ↦ Φ.unitaryAt w s g) = g :=
  infiniteAdelicUnitaryGroup.ofPlacesAlong_projAlong _ Φ.infiniteAdeleToComplex_star
    Φ.infiniteAdeleHomeomorphPi Φ.infiniteAdeleToComplex_eq_homeomorphPi g

/-- **`G_∞(s)` is the product of the complex unitary groups read through `Φ`**: the isomorphism
of topological groups `G_∞(s) ≃ₜ* ∏_w U(diag s)(ℂ)` sending `g` to `(Φ.unitaryAt w s g)_w`. -/
def placeEquiv (s : ι → ℤˣ) : infiniteAdelicUnitaryGroup E s ≃ₜ*
    (InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  infiniteAdelicUnitaryGroup.placeEquivAlong s _ Φ.infiniteAdeleToComplex_star
    Φ.infiniteAdeleHomeomorphPi Φ.infiniteAdeleToComplex_eq_homeomorphPi

/-- The component of `Φ.placeEquiv s g` at `w` is `Φ.unitaryAt w s g`. -/
@[simp]
theorem placeEquiv_apply (s : ι → ℤˣ) (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    Φ.placeEquiv s g w = Φ.unitaryAt w s g :=
  infiniteAdelicUnitaryGroup.placeEquivAlong_apply _ Φ.infiniteAdeleToComplex_star
    Φ.infiniteAdeleHomeomorphPi Φ.infiniteAdeleToComplex_eq_homeomorphPi g w

/-- The inverse of `Φ.placeEquiv s` is `Φ.ofPlaces s`. -/
@[simp]
theorem placeEquiv_symm_apply (s : ι → ℤˣ)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    (Φ.placeEquiv s).symm p = Φ.ofPlaces s p :=
  (rfl)

end CMType

/-! ### The size of an element of `G_∞(s)` -/

namespace infiniteAdelicUnitaryGroup

open scoped Matrix.Norms.L2Operator

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- The size `‖x‖ = ∏_w ‖x_w‖` of `x ∈ G_∞(s)`: the product over the infinite places of the
operator norms of the components of `x`. -/
def size (x : infiniteAdelicUnitaryGroup E s) : ℝ :=
  ∏ w : InfinitePlace E, ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖

/-- The defining formula of `TauCeti.infiniteAdelicUnitaryGroup.size`. -/
theorem size_def (x : infiniteAdelicUnitaryGroup E s) :
    size x = ∏ w : InfinitePlace E, ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
  -- unfolds the definition
  (rfl)

/-- The size of an element of `G_∞(s)` is nonnegative. -/
theorem size_nonneg (x : infiniteAdelicUnitaryGroup E s) : 0 ≤ size x :=
  Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- For `ι` nonempty, the size of an element of `G_∞(s)` is at least `1`, as each factor is. -/
theorem one_le_size [Nonempty ι] (x : infiniteAdelicUnitaryGroup E s) : 1 ≤ size x :=
  Finset.one_le_prod₀ fun w _ ↦ one_le_norm_proj w x

/-- For `ι` nonempty, the identity of `G_∞(s)` has size `1`. -/
@[simp]
theorem size_one [Nonempty ι] : size (1 : infiniteAdelicUnitaryGroup E s) = 1 := by
  simp [size_def]

/-- The size is submultiplicative: `‖x y‖ ≤ ‖x‖ ‖y‖`, as the operator norm is at each place. -/
theorem size_mul_le (x y : infiniteAdelicUnitaryGroup E s) : size (x * y) ≤ size x * size y := by
  rw [size_def, size_def, size_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
  rw [map_mul, Subgroup.coe_mul, Units.val_mul]
  exact norm_mul_le _ _

/-- The size is invariant under inversion: at each place, an element of `U(diag s)(ℂ)` and its
inverse have the same operator norm. -/
@[simp]
theorem size_inv (x : infiniteAdelicUnitaryGroup E s) : size x⁻¹ = size x := by
  simp only [size_def, map_inv, Subgroup.coe_inv]
  exact Finset.prod_congr rfl fun w _ ↦ norm_val_inv_of_mem_unitaryGroupOf
    (diagonal_intCast_units_mem_unitary s) (proj s w x).property

/-- The size is continuous on `G_∞(s)`. -/
theorem continuous_size : Continuous (size (E := E) (s := s)) :=
  continuous_finsetProd _ fun w _ ↦ continuous_norm.comp <|
    Units.continuous_val.comp <| continuous_subtypeVal.comp (continuous_proj w)

/-- The operator norm of each component of `x ∈ G_∞(s)` is at most the size of `x`. -/
theorem norm_proj_le_size (x : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ size x := by
  -- For `ι` empty the component is `0`; otherwise the other factors are at least `1`.
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (norm_le_zero_iff.2 (Subsingleton.elim _ _)).trans (size_nonneg x)
  rw [size_def, Finset.prod_eq_multiset_prod]
  exact Multiset.mem_le_prod_of_one_le (fun v ↦ one_le_norm_proj v x) (Finset.mem_univ_val w)

open Filter Topology in
/-- **The boxes about `1` form a basis of neighbourhoods.** The sets of `u ∈ G_∞(s)` whose
components at all infinite places are within `δ > 0` of the identity in the operator norm form a
basis of neighbourhoods of `1`. -/
theorem hasBasis_nhds_one_norm_proj_sub_one_le :
    (𝓝 (1 : infiniteAdelicUnitaryGroup E s)).HasBasis (fun δ : ℝ ↦ 0 < δ)
      fun δ ↦ {u | ∀ w, ‖((proj s w u : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ} := by
  -- `G_∞(s)` carries the topology induced by the matrices of its components.
  have hind : IsInducing fun (u : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) ↦
      ((proj s w u : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [← placeEquiv_apply]
    exact (IsInducing.piMap fun _ ↦ unitaryGroupOf.isInducing_val
      (isUnit_diagonal_intCast_units s)).comp (placeEquiv E s).toHomeomorph.isInducing
  rw [hind.nhds_eq_comap]
  refine (Metric.nhds_basis_closedBall.comap _).congr (fun _ ↦ Iff.rfl) fun δ hδ ↦ ?_
  ext u
  simp [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]

/-- **Conjugation and the distance to `1`.** Conjugating by `z ∈ G_∞(s)` multiplies the distance
of each component to the identity by at most `‖z‖ ^ 2`, with `‖z‖` the size. -/
theorem norm_proj_conj_sub_one_le (z x : infiniteAdelicUnitaryGroup E s)
    (w : InfinitePlace E) :
    ‖((proj s w (z⁻¹ * x * z) : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤
      size z ^ 2 * ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (norm_le_zero_iff.2 (Subsingleton.elim _ _)).trans
      (mul_nonneg (pow_nonneg (size_nonneg z) 2) (norm_nonneg _))
  -- `(z⁻¹ x z)_w - 1 = z_w⁻¹ (x_w - 1) z_w`, and `z_w⁻¹` has the operator norm of `z_w`.
  set Z : Matrix ι ι ℂ := ((proj s w z : GL ι ℂ) : Matrix ι ι ℂ)
  have hinv : ‖(((proj s w z)⁻¹ : unitaryGroupOf _) : GL ι ℂ).val‖ = ‖Z‖ :=
    norm_val_inv_of_mem_unitaryGroupOf (diagonal_intCast_units_mem_unitary s) (proj s w z).property
  have heq : ((proj s w (z⁻¹ * x * z) : GL ι ℂ) : Matrix ι ι ℂ) - 1 =
      (((proj s w z)⁻¹ : unitaryGroupOf _) : GL ι ℂ).val *
        (((proj s w x : GL ι ℂ) : Matrix ι ι ℂ) - 1) * Z := by
    simp only [map_mul, map_inv, Subgroup.coe_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Z]
    congr 1
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one]
  rw [heq]
  calc _ ≤ ‖(((proj s w z)⁻¹ : unitaryGroupOf _) : GL ι ℂ).val‖ *
        ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ * ‖Z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖Z‖ ^ 2 * ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ := by rw [hinv]; ring
    _ ≤ _ := by gcongr; exact norm_proj_le_size z w

end infiniteAdelicUnitaryGroup

/-! ### Operator norms of the components read through a CM type -/

namespace CMType

open infiniteAdelicUnitaryGroup
open scoped Matrix.Norms.L2Operator

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) {ι : Type*}
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The component of `g ∈ G_∞(s)` at `w` read through `Φ_w` has the operator norm of the
component read through the embedding of `w`: the two differ at most by entrywise conjugation. -/
theorem norm_unitaryAt (w : InfinitePlace E) (g : infiniteAdelicUnitaryGroup E s) :
    ‖((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ)‖ = ‖((proj s w g : GL ι ℂ) : Matrix ι ι ℂ)‖ := by
  rw [coe_unitaryAt, coe_proj]
  by_cases h : w.embedding ∈ Φ
  · congr 2
    ext a
    simp [completionEmbedding_def, h]
  · have : Φ.infiniteAdeleToComplex w =
        (starRingEnd ℂ).comp (_root_.TauCeti.infiniteAdeleToComplex E w) := by
      ext a
      simp [completionEmbedding_def, h]
    rw [this, RingHom.coe_comp, ← Matrix.map_map]
    exact Matrix.l2_opNorm_map_star _

/-- The size of `x ∈ G_∞(s)` is the product of the operator norms of its components read through
`Φ`. -/
theorem size_eq_prod_norm_unitaryAt (x : infiniteAdelicUnitaryGroup E s) :
    size x = ∏ w, ‖((Φ.unitaryAt w s x : GL ι ℂ) : Matrix ι ι ℂ)‖ := by
  simp only [size_def, norm_unitaryAt]

end CMType

/-! ### `G(s)` as the product of `G_∞(s)` and `G_f` -/

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E) in
/-- **`G(s)` is the product of `G_∞(s)` and `G_f`** as a topological group:
`g ↦ (g_∞, g_f)`, the case of `Subgroup.prodContinuousMulEquiv` for
`G(s) = G_∞(s).prod G_f`. -/
def prodEquiv (s : ι → ℤˣ) :
    adelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι :=
  Subgroup.prodContinuousMulEquiv _ _

variable {s : ι → ℤˣ}

/-- `prodEquiv E s g = (g_∞, g_f)`. -/
@[simp]
theorem prodEquiv_apply (g : adelicUnitaryGroup E s) :
    prodEquiv E s g = (infinitePart E s g, finitePart E s g) :=
  Prod.ext (Subtype.ext ((Subgroup.coe_prodContinuousMulEquiv_apply_fst g).trans
      (coe_infinitePart g).symm))
    (Subtype.ext ((Subgroup.coe_prodContinuousMulEquiv_apply_snd g).trans (coe_finitePart g).symm))

/-- The archimedean component of `(prodEquiv E s).symm x` is `x.1`. -/
@[simp]
theorem infinitePart_prodEquiv_symm
    (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) :
    infinitePart E s ((prodEquiv E s).symm x) = x.1 :=
  Subtype.ext <| (coe_infinitePart _).trans
    (congr_arg Prod.fst (Subgroup.coe_prodContinuousMulEquiv_symm_apply x))

/-- The finite component of `(prodEquiv E s).symm x` is `x.2`. -/
@[simp]
theorem finitePart_prodEquiv_symm
    (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) :
    finitePart E s ((prodEquiv E s).symm x) = x.2 :=
  Subtype.ext <| (coe_finitePart _).trans
    (congr_arg Prod.snd (Subgroup.coe_prodContinuousMulEquiv_symm_apply x))

/-- The archimedean matrix of `(prodEquiv E s).symm x` is that of `x.1`. -/
@[simp]
theorem prodEquiv_symm_apply_fst
    (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) :
    ((prodEquiv E s).symm x : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 =
      (x.1 : GL ι (InfiniteAdeleRing E)) :=
  congr_arg Prod.fst (Subgroup.coe_prodContinuousMulEquiv_symm_apply x)

/-- The finite matrix of `(prodEquiv E s).symm x` is that of `x.2`. -/
@[simp]
theorem prodEquiv_symm_apply_snd
    (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) :
    ((prodEquiv E s).symm x : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 = (x.2 : GL ι 𝔸ᶠ[E]) :=
  congr_arg Prod.snd (Subgroup.coe_prodContinuousMulEquiv_symm_apply x)

/-- `(prodEquiv E s).symm (g, 1)` is the archimedean element `g` of `G(s)`. -/
@[simp]
theorem prodEquiv_symm_mk_one (g : infiniteAdelicUnitaryGroup E s) :
    (prodEquiv E s).symm (g, 1) = ofInfinite E s g :=
  Subtype.ext <| (Subgroup.coe_prodContinuousMulEquiv_symm_apply _).trans (coe_ofInfinite g).symm

/-- `(prodEquiv E s).symm (1, g)` is the finite element `g` of `G(s)`. -/
@[simp]
theorem prodEquiv_symm_one_mk (g : finiteAdelicUnitaryGroup E ι) :
    (prodEquiv E s).symm (1, g) = ofFinite E s g :=
  Subtype.ext <| (Subgroup.coe_prodContinuousMulEquiv_symm_apply _).trans (coe_ofFinite g).symm

/-- `(prodEquiv E s).symm (z, k)` is the product of the finite element `k` and the archimedean
element `z` of `G(s)`. -/
theorem prodEquiv_symm_mk (z : infiniteAdelicUnitaryGroup E s) (k : finiteAdelicUnitaryGroup E ι) :
    (prodEquiv E s).symm (z, k) = ofFinite E s k * ofInfinite E s z := by
  rw [← prodEquiv_symm_one_mk, ← prodEquiv_symm_mk_one, ← map_mul, Prod.mk_mul_mk, one_mul,
    mul_one]

/-- The complex matrix of `g ∈ G(s)` at an infinite place `w` is the matrix of the component at
`w` of its archimedean part `g_∞`. -/
theorem archMatrixAt_eq_coe_proj_infinitePart (w : InfinitePlace E) (g : adelicUnitaryGroup E s) :
    archMatrixAt w g =
      ((infiniteAdelicUnitaryGroup.proj s w (infinitePart E s g) : GL ι ℂ) : Matrix ι ι ℂ) := by
  ext i j
  simp

open scoped Matrix.Norms.L2Operator in
/-- For `ι` nonempty, at each infinite place, the complex matrix of an adelic unitary matrix has
operator norm at least one, regardless of the signs of its form. -/
theorem one_le_norm_archMatrixAt [Nonempty ι] (w : InfinitePlace E)
    (g : adelicUnitaryGroup E s) : 1 ≤ ‖adelicUnitaryGroup.archMatrixAt w g‖ := by
  rw [archMatrixAt_eq_coe_proj_infinitePart]
  exact infiniteAdelicUnitaryGroup.one_le_norm_proj w _

variable (s) in
open scoped Matrix.Norms.L2Operator in
/-- For a compact set `C` of `G_f`, the points of `G(s)` with finite component in `C` whose complex
matrix has operator norm at most `R` at every infinite place form a compact set. -/
theorem isCompact_setOf_finitePart_mem_and_norm_archMatrixAt_le
    {C : Set (finiteAdelicUnitaryGroup E ι)} (hC : IsCompact C) (R : ℝ) :
    IsCompact {k : adelicUnitaryGroup E s | finitePart E s k ∈ C ∧
      ∀ w, ‖archMatrixAt w k‖ ≤ R} := by
  let e := (prodEquiv E s).toHomeomorph.trans
    ((infiniteAdelicUnitaryGroup.placeEquiv E s).toHomeomorph.prodCongr (Homeomorph.refl _))
  have hset : {k : adelicUnitaryGroup E s | finitePart E s k ∈ C ∧
      ∀ w, ‖archMatrixAt w k‖ ≤ R} =
      e ⁻¹' ((Set.univ.pi fun _ ↦
        {u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) |
          ‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ R}) ×ˢ C) := by
    ext k
    simp [e, archMatrixAt_eq_coe_proj_infinitePart, and_comm]
  rw [hset, e.isCompact_preimage]
  exact (isCompact_univ_pi fun _ ↦ unitaryGroupOf.isCompact_setOf_norm_le
    (isUnit_diagonal_intCast_units s) R).prod hC

end adelicUnitaryGroup

end TauCeti
