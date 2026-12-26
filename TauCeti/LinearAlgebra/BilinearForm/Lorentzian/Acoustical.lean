/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Prod

/-!
# Acoustical forms

Let `h` be a bilinear form on a module `V`, `c` a scalar and `v ∈ V`. The *acoustical form* of
speed `c` and velocity `v` over `h` is the bilinear form on `R × V`
`((a, X), (b, Y)) ↦ -c² a b + h (X - a v) (Y - b v)`,
that is `g = -c² dt² + h (dx - v dt, dx - v dt)`. It is the pointwise form of the acoustical
metric of a fluid with sound speed `c` and velocity `v`, whose sound cones are its causal cones,
and `B = (1, v)` is the material derivative direction `∂ₜ + v`.

The form is symmetric exactly when `h` is, and restricts to `h` on the spatial factor `0 × V`.
`B` is `g`-orthogonal to `0 × V`, and `g (X, B) = -c² dt(X)` for every `X`. When `c = 0` and `h`
is left-separating, the radical of `g` is the line spanned by `B`. Over a domain, when `c ≠ 0` the
form is nondegenerate exactly when `h` is; over a field, for finite-dimensional `V`, its inverse is
then `g⁻¹ = -c⁻² B ⊗ B + h⁻¹`, where `h⁻¹` acts on the restrictions of covectors to `0 × V`. In
particular `g⁻¹(dt, dt) = -c⁻²`.

Over `ℝ`, for finite-dimensional `V`, the acoustical form is Lorentzian exactly when `c ≠ 0` and
`h` is symmetric and positive definite. For positive definite `h`, the spatial factor `ker dt` is
spacelike, so every causal vector has nonzero time component, and the vector `(1, Y)` is
timelike, null or causal according as `h (Y - v) (Y - v)` is less than, equal to or at most `c²`.
In particular `∂ₜ = (1, 0)` is timelike exactly when the flow is subsonic, `h v v < c²`, while
`B` is timelike whenever `c ≠ 0`. For an inner product space, the acoustical form is the
pullback of the Minkowski form along `(a, X) ↦ (c a, X - a v)`.

This *acoustical frame map* has determinant `c`, and pulls `-dt² + h` back to `g` over every ring.
So the Gram determinant of `g` is `-c²` times that of `h`. A Galilean boost `(a, X) ↦ (a, X + a w)`
changes the velocity `v` to `v - w`.

## Main definitions

* `LinearMap.BilinForm.acousticalForm`: the acoustical form `-c² dt² + h (dx - v dt, dx - v dt)`.
* `TauCeti.acousticalFrame`: the acoustical frame map `(a, X) ↦ (c a, X - a v)`.
* `TauCeti.acousticalToMinkowski`: for `c ≠ 0`, the acoustical frame map as a continuous linear
  equivalence.

## Main results

* `LinearMap.BilinForm.isSymm_acousticalForm_iff`: the acoustical form is symmetric exactly when
  `h` is.
* `LinearMap.BilinForm.acousticalForm_apply_mk_one_velocity_left`: `g (1, v) X = -c² X.1`.
* `LinearMap.BilinForm.compl₁₂_inr_acousticalForm`: the acoustical form restricts to `h` on
  `0 × V`.
* `LinearMap.BilinForm.ker_acousticalForm_zero`: for `c = 0` and left-separating `h`, the radical
  is the line spanned by `(1, v)`.
* `LinearMap.BilinForm.nondegenerate_acousticalForm_iff`: over a domain, the acoustical form is
  nondegenerate exactly when `c ≠ 0` and `h` is nondegenerate.
* `LinearMap.BilinForm.toDual_symm_acousticalForm` and
  `LinearMap.BilinForm.acousticalForm_toDual_symm_toDual_symm`: the musical isomorphism and the
  inverse form, `g⁻¹ = -c⁻² B ⊗ B + h⁻¹`; `LinearMap.BilinForm.dualForm_acousticalForm_apply` states
  the latter for `LinearMap.BilinForm.dualForm`.
* `LinearMap.BilinForm.isLorentzian_acousticalForm_iff`: the acoustical form is Lorentzian exactly
  when `c ≠ 0` and `h` is symmetric and positive definite.
* `LinearMap.BilinForm.isCausal_acousticalForm_mk_one_iff` and its companions: the sound cone
  `h (Y - v) (Y - v) ≤ c²`.
* `LinearMap.BilinForm.acousticalForm_innerₗ`: for an inner product space, the acoustical form is
  the pullback of the Minkowski form along `(a, X) ↦ (c a, X - a v)`.
* `TauCeti.det_acousticalFrame` and `LinearMap.BilinForm.det_toMatrix_acousticalForm`: the
  determinants of the frame map and of the Gram matrix. For an inner product and an orthonormal
  basis, `LinearMap.BilinForm.det_toMatrix_acousticalForm_innerₗ`: the Gram determinant is `-c²`.
* `LinearMap.BilinForm.isLorentzian_acousticalForm_innerₗ`: over a finite-dimensional inner
  product space the acoustical form of nonzero speed is Lorentzian.
* `LinearMap.BilinForm.acousticalForm_apply_mk_add_smul_mk_add_smul`: Galilean covariance.

## References

* W. G. Unruh, *Experimental black-hole evaporation?*, Phys. Rev. Lett. **46** (1981), 1351–1353.
* M. Visser, *Acoustic black holes: horizons, ergospheres and Hawking radiation*, Classical
  Quantum Gravity **15** (1998), 1767–1791, §2.
* D. Christodoulou, *The Formation of Shocks in 3-Dimensional Fluids*, EMS Monographs in
  Mathematics, 2007, Chapter 1.
-/

public section

open Module

namespace LinearMap.BilinForm

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {h : LinearMap.BilinForm R V} {c : R} {v : V}

variable (h c v) in
/-- The *acoustical form* of speed `c` and velocity `v` over the spatial form `h`, on `R × V`:
`((a, X), (b, Y)) ↦ -c² a b + h (X - a • v) (Y - b • v)`, that is
`-c² dt² + h (dx - v dt, dx - v dt)`. -/
def acousticalForm : LinearMap.BilinForm R (R × V) :=
  -(c ^ 2) • (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R V) (LinearMap.fst R R V) +
    h.compl₁₂ (LinearMap.snd R R V - (LinearMap.fst R R V).smulRight v)
      (LinearMap.snd R R V - (LinearMap.fst R R V).smulRight v)

/-- Evaluation of the acoustical form. -/
@[simp]
theorem acousticalForm_apply (p q : R × V) :
    h.acousticalForm c v p q = -(c ^ 2 * (p.1 * q.1)) + h (p.2 - p.1 • v) (q.2 - q.1 • v) := by
  simp [acousticalForm]

/-- The acoustical form is symmetric exactly when the spatial form is. -/
theorem isSymm_acousticalForm_iff : (h.acousticalForm c v).IsSymm ↔ h.IsSymm := by
  refine ⟨fun hg ↦ ⟨fun X Y ↦ by simpa using hg.eq (0, X) (0, Y)⟩, fun hh ↦ ⟨fun p q ↦ ?_⟩⟩
  rw [acousticalForm_apply, acousticalForm_apply, hh.eq (p.2 - p.1 • v)]
  ring

/-- The acoustical form pairs `B = (1, v)` with a vector `q` to `-c² q.1`, that is
`g (B, X) = -c² dt(X)`. In particular `g (B, B) = -c²` and `B` is orthogonal to `0 × V`. -/
theorem acousticalForm_apply_mk_one_velocity_left (q : R × V) :
    h.acousticalForm c v (1, v) q = -(c ^ 2 * q.1) := by
  simp

/-- The acoustical form pairs a vector `p` with `B = (1, v)` to `-c² p.1`. -/
theorem acousticalForm_apply_mk_one_velocity_right (p : R × V) :
    h.acousticalForm c v p (1, v) = -(c ^ 2 * p.1) := by
  simp

/-- The square of `(1, Y)` for the acoustical form is `-c² + h (Y - v) (Y - v)`. -/
theorem acousticalForm_apply_mk_one_self (Y : V) :
    h.acousticalForm c v (1, Y) (1, Y) = -c ^ 2 + h (Y - v) (Y - v) := by
  simp

/-- **The sound cone.** The vector `(1, Y)`, that is `∂ₜ + Y`, is null for the acoustical form
exactly when `h (Y - v) (Y - v) = c²`, that is `|Y - v|_h = |c|`. -/
theorem isNull_acousticalForm_mk_one_iff [Nontrivial R] (Y : V) :
    (h.acousticalForm c v).IsNull (1, Y) ↔ h (Y - v) (Y - v) = c ^ 2 := by
  rw [isNull_iff, acousticalForm_apply_mk_one_self, neg_add_eq_zero, eq_comm]
  simp

/-- The acoustical form restricts to the spatial form `h` on the spatial factor `0 × V`. -/
@[simp]
theorem compl₁₂_inr_acousticalForm :
    (h.acousticalForm c v).compl₁₂ (LinearMap.inr R R V) (LinearMap.inr R R V) = h := by
  ext X Y
  simp

/-- **The radical of a degenerate acoustical form.** For `c = 0` and left-separating `h`, the
vectors orthogonal to everything are exactly the multiples of `B = (1, v)`. -/
theorem ker_acousticalForm_zero (hh : LinearMap.SeparatingLeft h) :
    LinearMap.ker (h.acousticalForm 0 v) = R ∙ ((1 : R), v) := by
  ext p
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hp
    have hX : p.2 - p.1 • v = 0 := hh _ fun Y ↦ by simpa using congr($hp (0, Y))
    exact ⟨p.1, Prod.ext (by simp) (by simp [(sub_eq_zero.mp hX).symm])⟩
  · rintro ⟨a, rfl⟩
    exact LinearMap.ext fun q ↦ by simp

/-- **Nondegeneracy of the acoustical form.** Over a domain, the acoustical form is nondegenerate
exactly when the speed `c` is nonzero and the spatial form `h` is nondegenerate. -/
theorem nondegenerate_acousticalForm_iff [IsDomain R] :
    (h.acousticalForm c v).Nondegenerate ↔ c ≠ 0 ∧ h.Nondegenerate := by
  constructor
  · intro hg
    refine ⟨?_, ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩⟩
    · rintro rfl
      simpa using hg.1 (1, v) fun q ↦ by simp
    · simpa using hg.1 (0, X) fun q ↦ by simp [hX]
    · simpa using hg.2 (0, Y) fun p ↦ by simp [hY]
  · rintro ⟨hc, hh⟩
    -- Pairing with `B = (1, v)` kills the time component, and `h` then kills the spatial one.
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · have h1 : p.1 = 0 := by simpa [hc] using hp (1, v)
      exact Prod.ext h1 (hh.1 _ fun Y ↦ by simpa [h1] using hp (0, Y))
    · have h1 : q.1 = 0 := by simpa [hc] using hq (1, v)
      exact Prod.ext h1 (hh.2 _ fun X ↦ by simpa [h1] using hq (0, X))

/-- An acoustical form of nonzero speed over a nondegenerate spatial form is nondegenerate. -/
theorem nondegenerate_acousticalForm [IsDomain R] (hh : h.Nondegenerate) (hc : c ≠ 0) :
    (h.acousticalForm c v).Nondegenerate :=
  nondegenerate_acousticalForm_iff.mpr ⟨hc, hh⟩

end CommRing

end LinearMap.BilinForm

namespace TauCeti

section Frame

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The *acoustical frame map* `(a, X) ↦ (c a, X - a v)`. It carries the material direction `(1, v)`
to `(c, 0)`, and pulls `-dt² + h` back to the acoustical form of speed `c` and velocity `v`. -/
def acousticalFrame (c : R) (v : V) : Module.End R (R × V) :=
  (c • LinearMap.fst R R V).prod (LinearMap.snd R R V - (LinearMap.fst R R V).smulRight v)

/-- Evaluation of the acoustical frame map. -/
@[simp]
theorem acousticalFrame_apply (c : R) (v : V) (p : R × V) :
    acousticalFrame c v p = (c * p.1, p.2 - p.1 • v) := (rfl)

/-- **The determinant of the acoustical frame map is the speed.** -/
theorem det_acousticalFrame [Module.Free R V] [Module.Finite R V] (c : R) (v : V) :
    LinearMap.det (acousticalFrame c v) = c := by
  rw [LinearMap.det_eq_det_mul_det_of_fst_apply_inr fun y ↦ by simp]
  have h₁ : LinearMap.fst R R V ∘ₗ acousticalFrame c v ∘ₗ LinearMap.inl R R V =
      c • LinearMap.id := LinearMap.ext fun a ↦ by simp
  have h₂ : LinearMap.snd R R V ∘ₗ acousticalFrame c v ∘ₗ LinearMap.inr R R V = LinearMap.id :=
    LinearMap.ext fun X ↦ by simp
  rw [h₁, h₂]
  simp

end Frame

section FrameEquiv

variable {K V : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module K V] [ContinuousSMul K V]

/-- The acoustical frame map `(a, X) ↦ (c a, X - a v)` as a continuous linear equivalence, for
`c ≠ 0`. For an inner product space it turns the acoustical form of speed `c` and velocity `v` into
the Minkowski form, by `LinearMap.BilinForm.acousticalForm_innerₗ`. -/
def acousticalToMinkowski (c : K) (hc : c ≠ 0) (v : V) : (K × V) ≃L[K] K × V :=
  (ContinuousLinearEquiv.unitsEquivAut K (Units.mk0 c hc)).skewProd (.refl K V)
    (-(ContinuousLinearMap.id K K).smulRight v)

/-- The value of the isomorphism `acousticalToMinkowski`. -/
@[simp]
theorem acousticalToMinkowski_apply (c : K) (hc : c ≠ 0) (v : V) (p : K × V) :
    acousticalToMinkowski c hc v p = (c * p.1, p.2 - p.1 • v) := by
  simp [acousticalToMinkowski, ContinuousLinearEquiv.skewProd_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm, sub_eq_add_neg]

/-- The linear map underlying `acousticalToMinkowski` is the acoustical frame map. -/
@[simp]
theorem coe_acousticalToMinkowski (c : K) (hc : c ≠ 0) (v : V) :
    ((acousticalToMinkowski c hc v).toLinearEquiv : K × V →ₗ[K] K × V) = acousticalFrame c v :=
  LinearMap.ext fun p ↦
    (acousticalToMinkowski_apply c hc v p).trans (acousticalFrame_apply c v p).symm

/-- The value of the inverse of the isomorphism `acousticalToMinkowski`. -/
@[simp]
theorem acousticalToMinkowski_symm_apply (c : K) (hc : c ≠ 0) (v : V) (q : K × V) :
    (acousticalToMinkowski c hc v).symm q = (c⁻¹ * q.1, q.2 + (c⁻¹ * q.1) • v) := by
  simp [acousticalToMinkowski, ContinuousLinearEquiv.skewProd_symm_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply_symm, mul_comm]

end FrameEquiv

end TauCeti

namespace LinearMap.BilinForm

section Frame

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

open TauCeti

/-- The acoustical form is the pullback of the acoustical form of unit speed and zero velocity along
the acoustical frame map. -/
theorem acousticalForm_eq_comp_acousticalFrame (h : LinearMap.BilinForm R V) (c : R) (v : V) :
    h.acousticalForm c v =
      (h.acousticalForm 1 0).comp (acousticalFrame c v) (acousticalFrame c v) := by
  refine LinearMap.ext₂ fun p q ↦ ?_
  simp only [comp_apply, acousticalForm_apply, acousticalFrame_apply, smul_zero, sub_zero]
  ring

/-- **The Gram determinant of the acoustical form.** In the basis of `R × V` made of `(1, 0)` and
the vectors `(0, bᵢ)`, it is `-c²` times the Gram determinant of the spatial form in the basis
`b`. -/
theorem det_toMatrix_acousticalForm {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R V)
    (h : LinearMap.BilinForm R V) (c : R) (v : V) :
    (toMatrix ((Basis.singleton Unit R).prod b) (h.acousticalForm c v)).det =
      -c ^ 2 * (toMatrix b h).det := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hblock : toMatrix ((Basis.singleton Unit R).prod b) (h.acousticalForm 1 0) =
      Matrix.fromBlocks (-1) 0 0 (toMatrix b h) := by
    ext (i | i) (j | j) <;> simp [toMatrix_apply]
  rw [acousticalForm_eq_comp_acousticalFrame, det_toMatrix_comp _ ((Basis.singleton Unit R).prod b),
    LinearMap.det_toMatrix, det_acousticalFrame, hblock, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- **Galilean covariance.** The boost `(a, X) ↦ (a, X + a w)` pulls the acoustical form of velocity
`v` back to the acoustical form of the same speed and velocity `v - w`. -/
theorem acousticalForm_apply_mk_add_smul_mk_add_smul (h : LinearMap.BilinForm R V) (c : R)
    (v w : V) (p q : R × V) :
    h.acousticalForm c v (p.1, p.2 + p.1 • w) (q.1, q.2 + q.1 • w) =
      h.acousticalForm c (v - w) p q := by
  have (r : R × V) : r.2 + r.1 • w - r.1 • v = r.2 - r.1 • (v - w) := by
    rw [smul_sub]
    abel
  simp only [acousticalForm_apply, this]

end Frame

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {h : LinearMap.BilinForm K V} {c : K} {v : V}

/-- **The musical isomorphism of the acoustical form.** For `c ≠ 0` and nondegenerate `h`, the
vector `g`-dual to a covector `ξ` is `-c⁻² ξ(B) B + (0, h^♯(ξ ∘ inr))`, where `B = (1, v)` and
`h^♯` is the musical isomorphism of `h`. -/
theorem toDual_symm_acousticalForm (hh : h.Nondegenerate) (hc : c ≠ 0) (ξ : Dual K (K × V)) :
    ((h.acousticalForm c v).toDual (nondegenerate_acousticalForm hh hc)).symm ξ =
      (-(ξ (1, v) / c ^ 2)) • ((1 : K), v) +
        (0, (h.toDual hh).symm (ξ ∘ₗ LinearMap.inr K K V)) := by
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun ⟨b, Y⟩ ↦ ?_
  -- Split `ξ` along `B = (1, v)`.
  rw [toDual_def, acousticalForm_apply, LinearMap.map_eq_fst_smul_add ξ v (b, Y)]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero,
    add_sub_cancel_left, apply_toDual_symm_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.inr_apply]
  field_simp

/-- **The inverse acoustical form.** For `c ≠ 0` and nondegenerate `h`, the inverse form
`g⁻¹(ξ, η) = g(ξ^♯, η^♯)` is `-c⁻² ξ(B) η(B) + h⁻¹(ξ ∘ inr, η ∘ inr)`, where `B = (1, v)` and
`h⁻¹(α, β) = h(α^♯, β^♯)`. -/
theorem acousticalForm_toDual_symm_toDual_symm (hh : h.Nondegenerate) (hc : c ≠ 0)
    (ξ η : Dual K (K × V)) :
    h.acousticalForm c v
        (((h.acousticalForm c v).toDual (nondegenerate_acousticalForm hh hc)).symm ξ)
        (((h.acousticalForm c v).toDual (nondegenerate_acousticalForm hh hc)).symm η) =
      -(ξ (1, v) * η (1, v) / c ^ 2) +
        h ((h.toDual hh).symm (ξ ∘ₗ LinearMap.inr K K V))
          ((h.toDual hh).symm (η ∘ₗ LinearMap.inr K K V)) := by
  rw [apply_toDual_symm_apply, toDual_symm_acousticalForm hh hc, apply_toDual_symm_apply]
  simp only [map_add, map_smul, smul_eq_mul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.inr_apply]
  ring

/-- **The dual form of the acoustical form.** For `c ≠ 0` and nondegenerate `h`, the dual form of
`g` takes the value `-c⁻² ξ(B) η(B) + h⁻¹(ξ ∘ inr, η ∘ inr)` on covectors `ξ` and `η`, where
`B = (1, v)` and `h⁻¹` is the dual form of `h`. -/
theorem dualForm_acousticalForm_apply (hh : h.Nondegenerate) (hc : c ≠ 0) (ξ η : Dual K (K × V)) :
    (h.acousticalForm c v).dualForm (nondegenerate_acousticalForm hh hc) ξ η =
      -(ξ (1, v) * η (1, v) / c ^ 2) +
        h.dualForm hh (ξ ∘ₗ LinearMap.inr K K V) (η ∘ₗ LinearMap.inr K K V) := by
  simp only [dualForm_apply, acousticalForm_toDual_symm_toDual_symm hh hc]

/-- The time differential `dt` is `g`-dual to `-c⁻² B`, where `B = (1, v)`. -/
theorem toDual_symm_acousticalForm_fst (hh : h.Nondegenerate) (hc : c ≠ 0) :
    ((h.acousticalForm c v).toDual (nondegenerate_acousticalForm hh hc)).symm
        (LinearMap.fst K K V) = (-(c ^ 2)⁻¹) • ((1 : K), v) := by
  rw [toDual_symm_acousticalForm hh hc, LinearMap.fst_comp_inr, map_zero]
  simp [div_eq_mul_inv]

/-- The time differential has inverse square `g⁻¹(dt, dt) = -c⁻²`. -/
theorem acousticalForm_toDual_symm_fst (hh : h.Nondegenerate) (hc : c ≠ 0) :
    h.acousticalForm c v
        (((h.acousticalForm c v).toDual (nondegenerate_acousticalForm hh hc)).symm
          (LinearMap.fst K K V))
        (((h.acousticalForm c v).toDual (nondegenerate_acousticalForm hh hc)).symm
          (LinearMap.fst K K V)) = -(c ^ 2)⁻¹ := by
  rw [apply_toDual_symm_apply, toDual_symm_acousticalForm_fst hh hc]
  simp

end Field

section PartialOrder

variable {R V : Type*} [CommRing R] [PartialOrder R] [AddCommGroup V] [Module R V]
  {h : LinearMap.BilinForm R V} {c : R} {v : V}

/-- **The spatial factor is spacelike.** For positive definite `h`, every vector of `ker dt`,
the tangent space of a slice `{t} × V`, is spacelike for the acoustical form. -/
theorem isSpacelike_acousticalForm_of_mem_ker_fst (hpos : h.toQuadraticMap.PosDef) {p : R × V}
    (hp : p ∈ LinearMap.ker (LinearMap.fst R R V)) : (h.acousticalForm c v).IsSpacelike p := by
  have h1 : p.1 = 0 := by simpa using LinearMap.mem_ker.mp hp
  rcases eq_or_ne p.2 0 with h2 | h2
  · exact isSpacelike_iff.mpr (Or.inr (Prod.ext h1 h2))
  · exact isSpacelike_iff.mpr (Or.inl (by simpa [h1] using hpos p.2 h2))

/-- **Causal vectors have nonzero time component.** For positive definite `h`, a causal vector of
the acoustical form is transverse to the slices: `dt(p) ≠ 0`. -/
theorem fst_ne_zero_of_isCausal_acousticalForm (hpos : h.toQuadraticMap.PosDef) {p : R × V}
    (hp : (h.acousticalForm c v).IsCausal p) : p.1 ≠ 0 := fun h1 ↦ by
  rcases isSpacelike_iff.mp (isSpacelike_acousticalForm_of_mem_ker_fst (c := c) (v := v) hpos
      (LinearMap.mem_ker.mpr (by simpa using h1)))
    with hs | hs
  · rcases isCausal_iff_or.mp hp with ht | hn
    · exact lt_asymm hs (isTimelike_iff.mp ht)
    · exact hs.ne' (isNull_iff.mp hn).1
  · exact hp.ne_zero hs

variable [IsOrderedAddMonoid R]

/-- **The open sound cone.** The vector `(1, Y)`, that is `∂ₜ + Y`, is timelike for the acoustical
form exactly when `h (Y - v) (Y - v) < c²`, that is `|Y - v|_h < |c|`. -/
theorem isTimelike_acousticalForm_mk_one_iff (Y : V) :
    (h.acousticalForm c v).IsTimelike (1, Y) ↔ h (Y - v) (Y - v) < c ^ 2 := by
  rw [isTimelike_iff, acousticalForm_apply_mk_one_self, neg_add_lt_iff_lt_add, add_zero]

/-- **The closed sound cone.** The vector `(1, Y)`, that is `∂ₜ + Y`, is causal for the acoustical
form exactly when `h (Y - v) (Y - v) ≤ c²`, that is `|Y - v|_h ≤ |c|`. -/
theorem isCausal_acousticalForm_mk_one_iff [Nontrivial R] (Y : V) :
    (h.acousticalForm c v).IsCausal (1, Y) ↔ h (Y - v) (Y - v) ≤ c ^ 2 := by
  rw [isCausal_iff_or, isTimelike_acousticalForm_mk_one_iff, isNull_acousticalForm_mk_one_iff,
    ← le_iff_lt_or_eq]

/-- **Subsonic flow.** The coordinate direction `∂ₜ = (1, 0)` is timelike for the acoustical form
exactly when the flow is subsonic, `h v v < c²`. -/
theorem isTimelike_acousticalForm_mk_one_zero_iff :
    (h.acousticalForm c v).IsTimelike (1, 0) ↔ h v v < c ^ 2 := by
  simp [isTimelike_acousticalForm_mk_one_iff]

end PartialOrder

section LinearOrder

variable {R V : Type*} [CommRing R] [LinearOrder R] [AddCommGroup V] [Module R V]
  {h : LinearMap.BilinForm R V} {c : R} {v : V}

/-- **`B` is timelike.** The material direction `B = (1, v)` is timelike for the acoustical form
exactly when `c ≠ 0`. -/
theorem isTimelike_acousticalForm_mk_one_velocity_iff [IsStrictOrderedRing R] :
    (h.acousticalForm c v).IsTimelike (1, v) ↔ c ≠ 0 := by
  simp [isTimelike_acousticalForm_mk_one_iff, sq_pos_iff]

/-- For `c ≠ 0`, a vector pairs negatively with the material direction `B = (1, v)` exactly when
its time component is positive. -/
theorem acousticalForm_mk_one_velocity_neg_iff [IsStrictOrderedRing R] (hc : c ≠ 0) (p : R × V) :
    h.acousticalForm c v (1, v) p < 0 ↔ 0 < p.1 := by
  rw [acousticalForm_apply_mk_one_velocity_left, neg_lt_zero,
    mul_pos_iff_of_pos_left (sq_pos_iff.2 hc)]

end LinearOrder

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {h : LinearMap.BilinForm ℝ V} {c : ℝ} {v : V}

/-- **The acoustical form is Lorentzian.** On `ℝ × V` with `V` finite-dimensional, the acoustical
form is Lorentzian exactly when the speed `c` is nonzero and the spatial form `h` is symmetric and
positive definite. -/
theorem isLorentzian_acousticalForm_iff [FiniteDimensional ℝ V] :
    (h.acousticalForm c v).IsLorentzian ↔ c ≠ 0 ∧ h.IsSymm ∧ h.toQuadraticMap.PosDef := by
  constructor
  · intro hg
    have hc := (nondegenerate_acousticalForm_iff.mp hg.nondegenerate).1
    refine ⟨hc, isSymm_acousticalForm_iff.mp hg.isSymm, fun X hX ↦ ?_⟩
    have := hg.apply_self_pos_of_apply_eq_zero (v := (1, v)) (w := (0, X))
      (by simp [sq_pos_iff, hc]) (by simp) (by simpa using hX)
    simpa using this
  · rintro ⟨hc, hh, hpos⟩
    refine isLorentzian_iff_exists_apply_self_neg.mpr
      ⟨isSymm_acousticalForm_iff.mpr hh, (1, v), by simp [sq_pos_iff, hc], fun p hp hp0 ↦ ?_⟩
    have h1 : p.1 = 0 := by simpa [hc] using hp
    have h2 : p.2 ≠ 0 := fun h2 ↦ hp0 (Prod.ext h1 h2)
    simpa [h1] using hpos p.2 h2

end Real

section InnerProductSpace

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} {v : E}

/-- Over the inner product, the acoustical form of unit speed and zero velocity is the Minkowski
form. -/
theorem acousticalForm_innerₗ_one_zero :
    acousticalForm (innerₗ E) 1 0 = TauCeti.minkowskiForm E := by
  refine LinearMap.ext₂ fun p q ↦ ?_
  simp [TauCeti.minkowskiForm_apply]

/-- **The acoustical form is a pullback of the Minkowski form.** Over the inner product, the
acoustical form of speed `c` and velocity `v` is the pullback of the Minkowski form along the
frame map `(a, X) ↦ (c a, X - a v)`, which carries `B = (1, v)` to `(c, 0)`. -/
theorem acousticalForm_innerₗ (c : ℝ) (v : E) :
    acousticalForm (innerₗ E) c v =
      (TauCeti.minkowskiForm E).comp (TauCeti.acousticalFrame c v)
        (TauCeti.acousticalFrame c v) := by
  rw [acousticalForm_eq_comp_acousticalFrame, acousticalForm_innerₗ_one_zero]

/-- The square of a vector for the acoustical form is `-(c a)² + |X - a v|²`. -/
theorem acousticalForm_innerₗ_apply_self (p : ℝ × E) :
    acousticalForm (innerₗ E) c v p p = -(c * p.1) ^ 2 + ‖p.2 - p.1 • v‖ ^ 2 := by
  rw [acousticalForm_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-- In the basis of `ℝ × E` made of `(1, 0)` and an orthonormal basis of `E`, the Gram determinant
of the acoustical form is `-c²`. -/
theorem det_toMatrix_acousticalForm_innerₗ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (c : ℝ) (v : E) :
    (toMatrix ((Basis.singleton Unit ℝ).prod b.toBasis) (acousticalForm (innerₗ E) c v)).det =
      -c ^ 2 := by
  rw [det_toMatrix_acousticalForm, toMatrix_innerₗ_orthonormalBasis, Matrix.det_one, mul_one]

/-- The volume density `√(-det g)` of the acoustical form is the speed `c`. -/
theorem sqrt_neg_det_toMatrix_acousticalForm_innerₗ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (hc : 0 ≤ c) (v : E) :
    √(-(toMatrix ((Basis.singleton Unit ℝ).prod b.toBasis)
      (acousticalForm (innerₗ E) c v)).det) = c := by
  rw [det_toMatrix_acousticalForm_innerₗ, neg_neg, Real.sqrt_sq hc]

/-- The acoustical form of nonzero speed over a finite-dimensional inner product space is
Lorentzian. -/
theorem isLorentzian_acousticalForm_innerₗ [FiniteDimensional ℝ E] (hc : c ≠ 0) (v : E) :
    (acousticalForm (innerₗ E) c v).IsLorentzian :=
  isLorentzian_acousticalForm_iff.2
    ⟨hc, TauCeti.isSymm_innerₗ, TauCeti.posDef_toQuadraticMap_innerₗ⟩

end InnerProductSpace

end LinearMap.BilinForm
