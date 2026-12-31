/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
public import TauCeti.Algebra.Lie.Weights.Borel
import TauCeti.Algebra.Lie.Current.ContinuousCohomology
import TauCeti.Algebra.Lie.Dual
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.Topology.Algebra.Algebra.Subalgebra
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Hamiltonian reduction of the space of connections

Let `κ` be an invariant symmetric form on a Lie algebra `L`, and let `𝔫` be a Lie subalgebra. The
functions `H_x(A) = Res κ(A, x) dt` on the space of connections `d + A dt` generate the
infinitesimal gauge transformations `A ↦ x' + [A, x]` for the affine Poisson bracket
(`TauCeti.CurrentAlgebra.affinePoisson`). The functions `H_x` with `x ∈ 𝔫((t))` are therefore the
components of a moment map for the action of `𝔫((t))`. This file carries out the Hamiltonian
reduction of the space of connections at the level of this moment map through a fixed connection
`d + A₀ dt`.

The level set is cut out by the **constraint functions** `Φ_x = H_x - H_x(A₀)` for `x ∈ 𝔫((t))`. Its
ideal is the closed ideal which they generate, and the reduced algebra consists of the classes of
the functions `g` with `{Φ_x, g}` in the ideal for all `x ∈ 𝔫((t))`. On the level set, such
functions are invariant under the infinitesimal gauge transformations by `𝔫((t))`. The constraint
functions satisfy `{Φ_x, Φ_y} = Φ_[x,y] + {H_x, H_y}(A₀)`, so the ideal is coisotropic, and `𝔫((t))`
preserves the level set, exactly when the constants `{H_x, H_y}(A₀)` vanish. For a constant
`A₀ = f ∈ L` this means that `𝔫` is isotropic for `κ` and that `κ(f, ·)` is a character of `𝔫`.

For a nondegenerate `κ` on a split semisimple Lie algebra with Borel subalgebra `𝔟`, positive
nilradical `𝔫`, and a principal `sl₂` triple `(2ρ^∨, e, f)`, the level set through `d + f dt` is
`d + (f + 𝔟((t))) dt`. Its reduction is the **Drinfeld–Sokolov reduction**. Every connection in this
level set has a unique Drinfeld–Sokolov normal form
(`TauCeti.existsUnique_mem_positiveNilradical_expGauge_sub_mem_ker_ad_e`).

## Main definitions

* `TauCeti.CurrentAlgebra.constraint`: the constraint functions `Φ_x`.
* `TauCeti.CurrentAlgebra.constraintShift`: the substitution which subtracts from the coordinates
  the constraint functions given by a linear map `p : L → L`.
* `TauCeti.CurrentAlgebra.levelSet`, `TauCeti.CurrentAlgebra.levelIdeal`: the level set of the
  moment map through a connection, and its closed ideal.
* `TauCeti.CurrentAlgebra.evalReduced`: the value of an element of the reduced algebra at a
  connection in the level set.
* `TauCeti.CurrentAlgebra.DrinfeldSokolovAlgebra`, `TauCeti.CurrentAlgebra.drinfeldSokolovPoisson`:
  the reduced algebra of the Drinfeld–Sokolov reduction and its Poisson bracket.

## Main results

* `TauCeti.CurrentAlgebra.affinePoisson_constraint_constraint`: the brackets of the constraint
  functions.
* `TauCeti.CurrentAlgebra.mem_levelSet_iff_sub_mem`: the level set is `A₀ + 𝔫^⊥((t))`.
* `TauCeti.CurrentAlgebra.constraintShift_hamiltonian`: the substitution maps `H_x` to
  `H_x - Φ_(p x)`.
* `TauCeti.CurrentAlgebra.sub_constraintShift_mem_levelIdeal`: if `p` takes values in `𝔫`, the
  substitution is the identity modulo the ideal of the level set.
* `TauCeti.CurrentAlgebra.levelIdeal_le_ker_evalConnection_iff`: the zeros of the ideal are the
  connections in the level set.
* `TauCeti.CurrentAlgebra.levelIdeal_sup_regularIdeal_eq_top`: a criterion for the ideals of the
  level set and of the regular coordinate tuples to generate the whole algebra.
* `TauCeti.CurrentAlgebra.isCoisotropic_levelIdeal_iff` and
  `TauCeti.CurrentAlgebra.isCoisotropic_levelIdeal_one_tmul_iff`: the criteria for coisotropy.
* `TauCeti.CurrentAlgebra.isCoisotropic_levelIdeal_iff_add_mem_levelSet`: infinitesimal gauge
  transformations preserve the level set exactly when its ideal is coisotropic.
* `TauCeti.CurrentAlgebra.evalFirstOrder_vectorFieldDerivation_add_lie_of_mem_normalizer`: functions
  in the normalizer are invariant under infinitesimal gauge transformations on the level set.
* `TauCeti.CurrentAlgebra.continuous_reduction_levelIdeal`: the reduced bracket is jointly
  continuous.
* `TauCeti.CurrentAlgebra.mem_levelSet_positiveNilradical_iff`,
  `TauCeti.CurrentAlgebra.mem_levelSet_iff_sub_mem_layer_zero` and
  `TauCeti.CurrentAlgebra.isCoisotropic_levelIdeal_positiveNilradical`: the level set and the
  coisotropy of the Drinfeld–Sokolov reduction.
* `TauCeti.CurrentAlgebra.adConnection_gradientCurrent_mem_baseChange_layer_zero`: at a connection
  `d + A dt` in a level set for `𝔫((t))`, the gradient current `X` of a function in the normalizer
  satisfies `X' + [A, X] ∈ 𝔟((t))`.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

/-! ### Constraint functions -/

section Constraint

variable (b : Basis ι k L) (κ : LinearMap.BilinForm k L) (A₀ : currentAlgebra k L)

/-- **The constraint function** `Φ_x = H_x - H_x(A₀)` of a current `x` at the connection
`d + A₀ dt`. Its value at `d + A dt` is `Res κ(A - A₀, x) dt`. -/
def constraint : currentAlgebra k L →ₗ[k] LaurentCoordinateAlgebra ι k :=
  hamiltonian b - (Algebra.linearMap k _).comp (residueProductPairing k L κ A₀)

/-- The constraint function `Φ_x` differs from `H_x` by the constant `Res κ(A₀, x) dt`. -/
theorem constraint_apply (x : currentAlgebra k L) :
    constraint b κ A₀ x = hamiltonian b x - algebraMap k _ (residueProductPairing k L κ A₀ x) :=
  (rfl)

/-- The constraint function `Φ_x` depends continuously on the current `x`. -/
theorem continuous_constraint : Continuous (constraint b κ A₀) :=
  (continuous_hamiltonian b).sub
    ((isLocallyConstant_residueProductPairing k L κ A₀).comp (algebraMap k _)).continuous

/-- The constraint function `Φ_x` at the constant connection `d + f dt` is `H_x - κ(f, x₋₁)`, where
`x₋₁` is the coefficient of `t⁻¹` in `x`. -/
theorem constraint_one_tmul (f : L) (x : currentAlgebra k L) :
    constraint b κ (1 ⊗ₜ f) x = hamiltonian b x - algebraMap k _ (κ f (coeff k L (-1) x)) := by
  have h := coeff_baseChange_one_tmul k L κ.flip x f (-1)
  simp only [LinearMap.BilinForm.baseChange_flip, LinearMap.BilinForm.flip_apply] at h
  rw [constraint_apply, residueProductPairing_apply_eq_coeff_baseChange, h]

/-- The value of the constraint function `Φ_x` at the connection `d + A dt`. -/
@[simp]
theorem evalConnection_constraint (A x : currentAlgebra k L) :
    evalConnection b κ A (constraint b κ A₀ x) = residueProductPairing k L κ (A - A₀) x := by
  simp [constraint_apply]

/-- For a linear map `p : L → L`, the functions `q_(i,j) - Φ_x` with `x = t^(-1-j) ⊗ p (b i)` tend
to zero as `j → -∞`. -/
private theorem exists_coord_sub_constraint_mem (p : L →ₗ[k] L) :
    ∀ U ∈ nhds (0 : LaurentCoordinateAlgebra ι k), ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ),
      coord i j - constraint b κ A₀ (HahnSeries.single (-1 - j) 1 ⊗ₜ p (b i)) ∈ U := by
  intro U hU
  obtain ⟨M, -, hM⟩ := LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_iff.1 hU
  obtain ⟨P, hP⟩ := exists_mem_orderSubmodule k L A₀
  refine ⟨max M (-P).toNat, fun i j hj ↦ hM ?_⟩
  rw [Set.mem_ofPred_eq, map_sub, proj_coord_of_lt i (by omega), constraint_apply, map_sub,
    proj_hamiltonian_eq_zero b (single_tmul_mem_orderSubmodule k L (by omega) 1 _),
    residueProductPairing_single_tmul_right, sub_sub_cancel,
    coeff_eq_zero_of_mem_orderSubmodule k L hP (by omega)]
  simp

/-- **The substitution `q_(i,j) ↦ q_(i,j) - Φ_x` with `x = t^(-1-j) ⊗ p (b i)`**, for a linear map
`p : L → L` and the constraint functions at `d + A₀ dt`, as a continuous homomorphism. If `p` takes
values in `𝔫`, it is the identity modulo the ideal of the level set of the moment map of `𝔫((t))`
(`TauCeti.CurrentAlgebra.sub_constraintShift_mem_levelIdeal`). -/
def constraintShift (p : L →ₗ[k] L) :
    LaurentCoordinateAlgebra ι k →ₐ[k] LaurentCoordinateAlgebra ι k :=
  lift _ (exists_coord_sub_constraint_mem b κ A₀ p)

/-- The images of the coordinates under the substitution. -/
@[simp]
theorem constraintShift_coord (p : L →ₗ[k] L) (i : ι) (j : ℤ) :
    constraintShift b κ A₀ p (coord i j) =
      coord i j - constraint b κ A₀ (HahnSeries.single (-1 - j) 1 ⊗ₜ p (b i)) :=
  lift_coord _ i j

/-- The substitution is continuous. -/
theorem continuous_constraintShift (p : L →ₗ[k] L) : Continuous (constraintShift b κ A₀ p) :=
  continuous_lift _

/-- **The substitution on linear functions**: `H_x ↦ H_x - Φ_(p x)`. -/
@[simp]
theorem constraintShift_hamiltonian (p : L →ₗ[k] L) (x : currentAlgebra k L) :
    constraintShift b κ A₀ p (hamiltonian b x) =
      hamiltonian b x - constraint b κ A₀ (p.baseChange k⸨X⸩ x) := by
  -- Both sides are linear and continuous in `x`, and they agree on the modes.
  refine LinearMap.congr_fun (linearMap_ext_of_continuous b.span_eq
    (φ := (constraintShift b κ A₀ p).toLinearMap ∘ₗ hamiltonian b)
    (ψ := hamiltonian b - constraint b κ A₀ ∘ₗ (p.baseChange k⸨X⸩).restrictScalars k)
    ((continuous_constraintShift b κ A₀ p).comp (continuous_hamiltonian b))
    ((continuous_hamiltonian b).sub
      ((continuous_constraint b κ A₀).comp (continuous_baseChange p))) ?_) x
  rintro n _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = -1 - j := ⟨-1 - n, by ring⟩
  simp [hamiltonian_single_tmul]

variable {κ} (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- The constraint function `Φ_x` has the same Hamiltonian vector field as `H_x`. -/
@[simp]
theorem affinePoisson_constraint (x : currentAlgebra k L) :
    affinePoisson b hκ hκs (constraint b κ A₀ x) = affinePoisson b hκ hκs (hamiltonian b x) := by
  simp [constraint_apply]

/-- The derivative of `Φ_x` along a Hamiltonian vector field is that of `H_x`. -/
@[simp]
theorem affinePoisson_apply_constraint (g : LaurentCoordinateAlgebra ι k) (x : currentAlgebra k L) :
    affinePoisson b hκ hκs g (constraint b κ A₀ x) =
      affinePoisson b hκ hκs g (hamiltonian b x) := by
  simp [constraint_apply]

/-- **The bracket of constraint functions**: `{Φ_x, Φ_y} = Φ_[x,y] + {H_x, H_y}(A₀)`, where the
value of `{H_x, H_y}` at `d + A₀ dt` is `Res κ(x' + [A₀, x], y) dt`. -/
theorem affinePoisson_constraint_constraint (x y : currentAlgebra k L) :
    affinePoisson b hκ hκs (constraint b κ A₀ x) (constraint b κ A₀ y) =
      constraint b κ A₀ ⁅x, y⁆ + algebraMap k _
        (residueProductPairing k L κ (vectorFieldDerivation k L 1 x + ⁅A₀, x⁆) y) := by
  rw [← evalConnection_affinePoisson_hamiltonian_hamiltonian b hκ hκs]
  simp [constraint_apply, affinePoisson_hamiltonian_hamiltonian]

end Constraint

/-! ### The level set -/

section LevelSet

variable (κ : LinearMap.BilinForm k L) (𝔫 : LieSubalgebra k L) (A₀ : currentAlgebra k L)

/-- **The level set of the moment map** for the currents in `𝔫` through the connection
`d + A₀ dt`: the connections `d + A dt` with `Res κ(A - A₀, x) dt = 0` for all `x ∈ 𝔫((t))`. -/
def levelSet : Set (currentAlgebra k L) :=
  {A | ∀ x ∈ 𝔫.baseChange k⸨X⸩, residueProductPairing k L κ (A - A₀) x = 0}

variable {κ 𝔫 A₀} {A : currentAlgebra k L}

/-- The defining condition of the level set. -/
theorem mem_levelSet_iff :
    A ∈ levelSet κ 𝔫 A₀ ↔
      ∀ x ∈ 𝔫.baseChange k⸨X⸩, residueProductPairing k L κ (A - A₀) x = 0 := .rfl

variable (κ 𝔫 A₀) in
/-- The level set through a connection contains it. -/
@[simp]
theorem self_mem_levelSet : A₀ ∈ levelSet κ 𝔫 A₀ := by
  simp [mem_levelSet_iff]

/-- **The level set in terms of coefficients**: `d + A dt` lies in the level set through
`d + A₀ dt` exactly when every coefficient of `A - A₀` is orthogonal to `𝔫`. -/
theorem mem_levelSet_iff_forall_coeff :
    A ∈ levelSet κ 𝔫 A₀ ↔ ∀ n, ∀ x ∈ 𝔫, κ (coeff k L n (A - A₀)) x = 0 := by
  rw [mem_levelSet_iff]
  refine ⟨fun h n x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [residueProductPairing_single_tmul_right] using
      h _ (LieSubalgebra.tmul_mem_baseChange (HahnSeries.single (-1 - n) 1) hx)
  · -- The orthogonal complement of `A - A₀` is a `k((t))`-submodule containing `𝔫`.
    have hle : 𝔫.toSubmodule.baseChange k⸨X⸩ ≤
        LinearMap.ker (κ.baseChange k⸨X⸩ (A - A₀)) :=
      Submodule.baseChange_le_iff_le_comap.2 fun y hy ↦ by
        ext n
        simpa using h n y hy
    rw [residueProductPairing_apply_eq_coeff_baseChange,
      LinearMap.mem_ker.1 (hle (LieSubalgebra.mem_baseChange_iff.1 hx)), HahnSeries.coeff_zero]

/-- **The level set is an affine space.** Let `𝔫^⊥` be the submodule of the `y` with `κ(y, x) = 0`
for all `x ∈ 𝔫`. If `L ⧸ 𝔫^⊥` is projective, for instance over a field, then `d + A dt` lies in the
level set through `d + A₀ dt` exactly when `A - A₀` lies in `𝔫^⊥((t))`. -/
theorem mem_levelSet_iff_sub_mem
    [Module.Projective k (L ⧸ LinearMap.BilinForm.orthogonal (LinearMap.flip κ) 𝔫.toSubmodule)] :
    A ∈ levelSet κ 𝔫 A₀ ↔ A - A₀ ∈
      (LinearMap.BilinForm.orthogonal (LinearMap.flip κ) 𝔫.toSubmodule).baseChange k⸨X⸩ := by
  simp only [mem_levelSet_iff_forall_coeff, mem_baseChange_iff_forall_coeff_mem,
    LinearMap.BilinForm.mem_orthogonal_iff, LieSubalgebra.mem_toSubmodule, LinearMap.flip_apply]

end LevelSet

/-! ### The ideal of the level set -/

section LevelIdeal

variable (b : Basis ι k L) (κ : LinearMap.BilinForm k L) (𝔫 : LieSubalgebra k L)
  (A₀ : currentAlgebra k L)

/-- **The ideal of the level set** through `d + A₀ dt`: the closed ideal generated by the constraint
functions `Φ_x` of the currents `x ∈ 𝔫((t))`. Its zeros are the connections in the level set
(`TauCeti.CurrentAlgebra.levelIdeal_le_ker_evalConnection_iff`). -/
def levelIdeal : Ideal (LaurentCoordinateAlgebra ι k) :=
  (Ideal.span (constraint b κ A₀ '' (𝔫.baseChange k⸨X⸩ : Set (currentAlgebra k L)))).closure

/-- The ideal of the level set is the closure of the ideal generated by the constraint functions. -/
theorem levelIdeal_def :
    levelIdeal b κ 𝔫 A₀ =
      (Ideal.span
        (constraint b κ A₀ '' (𝔫.baseChange k⸨X⸩ : Set (currentAlgebra k L)))).closure :=
  (rfl)

/-- The ideal of the level set is closed. -/
theorem isClosed_levelIdeal :
    IsClosed (levelIdeal b κ 𝔫 A₀ : Set (LaurentCoordinateAlgebra ι k)) := by
  rw [levelIdeal_def]
  exact Ideal.isClosed_coe_closure _

variable {κ 𝔫 A₀}

/-- The constraint functions of the currents in `𝔫` lie in the ideal of the level set. -/
theorem constraint_mem_levelIdeal {x : currentAlgebra k L} (hx : x ∈ 𝔫.baseChange k⸨X⸩) :
    constraint b κ A₀ x ∈ levelIdeal b κ 𝔫 A₀ := by
  rw [levelIdeal_def]
  exact Ideal.le_closure _ (Ideal.subset_span ⟨x, hx, rfl⟩)

/-- If `p (b i) ∈ 𝔫` for all `i`, subtracting the constraint functions given by `p` from the
coordinates does not change a function modulo the ideal of the level set. -/
theorem sub_constraintShift_mem_levelIdeal {p : L →ₗ[k] L} (hp : ∀ i, p (b i) ∈ 𝔫)
    (g : LaurentCoordinateAlgebra ι k) :
    g - constraintShift b κ A₀ p g ∈ levelIdeal b κ 𝔫 A₀ :=
  sub_mem_of_forall_coord_sub_mem (φ := AlgHom.id k _) (isClosed_levelIdeal b κ 𝔫 A₀)
    continuous_id (continuous_constraintShift ..) (fun i j ↦ by
      rw [constraintShift_coord, AlgHom.id_apply, sub_sub_cancel]
      exact constraint_mem_levelIdeal b (LieSubalgebra.tmul_mem_baseChange _ (hp i))) g

/-- The ideal of the level set is the least closed ideal containing the constraint functions of the
currents in `𝔫`. -/
theorem levelIdeal_le_iff {J : Ideal (LaurentCoordinateAlgebra ι k)}
    (hJ : IsClosed (J : Set (LaurentCoordinateAlgebra ι k))) :
    levelIdeal b κ 𝔫 A₀ ≤ J ↔ ∀ x ∈ 𝔫.baseChange k⸨X⸩, constraint b κ A₀ x ∈ J := by
  rw [levelIdeal_def, Ideal.closure_le_iff hJ, Ideal.span_le, Set.subset_def,
    Set.forall_mem_image]
  simp only [SetLike.mem_coe]

/-- **The zeros of the ideal of the level set** are the connections in the level set. -/
theorem levelIdeal_le_ker_evalConnection_iff {A : currentAlgebra k L} :
    levelIdeal b κ 𝔫 A₀ ≤ RingHom.ker (evalConnection b κ A : _ →+* k) ↔ A ∈ levelSet κ 𝔫 A₀ := by
  -- For the discrete topology on `k`, evaluation is continuous, so its kernel is a closed ideal.
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  rw [levelIdeal_le_iff b (RingHom.isClosed_ker (continuous_evalConnection b κ A))]
  simp [mem_levelSet_iff]

/-- Functions in the ideal of the level set vanish at the connections in the level set. -/
theorem evalConnection_eq_zero_of_mem_levelIdeal {A : currentAlgebra k L}
    (hA : A ∈ levelSet κ 𝔫 A₀) {g : LaurentCoordinateAlgebra ι k}
    (hg : g ∈ levelIdeal b κ 𝔫 A₀) : evalConnection b κ A g = 0 :=
  RingHom.mem_ker.1 ((levelIdeal_le_ker_evalConnection_iff b).2 hA hg)

variable (κ 𝔫 A₀) in
/-- The ideal of the level set is proper. -/
theorem levelIdeal_ne_top [Nontrivial k] : levelIdeal b κ 𝔫 A₀ ≠ ⊤ := fun h ↦
  one_ne_zero <| (map_one (evalConnection b κ A₀)).symm.trans <|
    evalConnection_eq_zero_of_mem_levelIdeal b (self_mem_levelSet κ 𝔫 A₀) (h ▸ Submodule.mem_top)

/-- The ideal does not depend on the choice of a connection in the level set. -/
theorem levelIdeal_eq_of_mem_levelSet {A : currentAlgebra k L} (hA : A ∈ levelSet κ 𝔫 A₀) :
    levelIdeal b κ 𝔫 A = levelIdeal b κ 𝔫 A₀ := by
  rw [levelIdeal_def, levelIdeal_def, Set.image_congr fun x hx ↦ ?_]
  have h : residueProductPairing k L κ A x = residueProductPairing k L κ A₀ x := by
    simpa [sub_eq_zero] using mem_levelSet_iff.1 hA x hx
  simp [constraint_apply, h]

/-- If a coefficient of `A₀` in a negative degree pairs with an element of `𝔫` to a unit, then the
ideal of the level set through `d + A₀ dt` and the ideal of regular coordinate tuples generate the
whole algebra. -/
theorem levelIdeal_sup_regularIdeal_eq_top {n : ℤ} (hn : n < 0) {x : L} (hx : x ∈ 𝔫)
    (hu : IsUnit (κ (coeff k L n A₀) x)) :
    levelIdeal b κ 𝔫 A₀ ⊔ regularIdeal ι k = ⊤ := by
  let y : currentAlgebra k L := HahnSeries.single (-1 - n) 1 ⊗ₜ x
  have hy : hamiltonian b y ∈ regularIdeal ι k := mem_regularIdeal_iff.2 <|
    proj_hamiltonian_eq_zero b (single_tmul_mem_orderSubmodule k L (by push_cast; omega) 1 x)
  -- The constraint function of `y` is a unit constant modulo the ideal of regular tuples.
  have hΦ : constraint b κ A₀ y ∈ levelIdeal b κ 𝔫 A₀ :=
    constraint_mem_levelIdeal b (LieSubalgebra.tmul_mem_baseChange _ hx)
  have hc := sub_mem (Ideal.mem_sup_right hy) (Ideal.mem_sup_left hΦ)
  rw [constraint_apply, sub_sub_cancel, residueProductPairing_single_tmul_right, one_mul,
    sub_sub_cancel] at hc
  exact Ideal.eq_top_of_isUnit_mem _ hc (hu.map _)

/-! ### Coisotropy and the gauge action -/

variable (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- **Equivariance of the moment map.** The ideal of the level set is coisotropic for the affine
Poisson bracket exactly when the brackets `{H_x, H_y}` of the currents `x, y ∈ 𝔫((t))` vanish at a
connection `d + A dt` of the level set. -/
theorem isCoisotropic_levelIdeal_iff {A : currentAlgebra k L} (hA : A ∈ levelSet κ 𝔫 A₀) :
    (affinePoisson b hκ hκs).IsCoisotropic (levelIdeal b κ 𝔫 A₀) ↔
      ∀ x ∈ 𝔫.baseChange k⸨X⸩, ∀ y ∈ 𝔫.baseChange k⸨X⸩,
        residueProductPairing k L κ (vectorFieldDerivation k L 1 x + ⁅A, x⁆) y = 0 := by
  rw [← levelIdeal_eq_of_mem_levelSet b hA]
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · have h₁ := evalConnection_eq_zero_of_mem_levelIdeal b (self_mem_levelSet κ 𝔫 A) <|
      (PoissonBracket.isCoisotropic_iff _).1 h _ (constraint_mem_levelIdeal b hx) _
        (constraint_mem_levelIdeal b hy)
    rw [affinePoisson_constraint_constraint] at h₁
    simpa using h₁
  · refine (PoissonBracket.isCoisotropic_closure_span_iff _ fun g ↦
      (continuous_affinePoisson b hκ hκs).comp (.prodMk_right g)).2 ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [affinePoisson_constraint_constraint, h x hx y hy, map_zero, add_zero]
    exact constraint_mem_levelIdeal b ((𝔫.baseChange k⸨X⸩).lie_mem hx hy)

/-- If the ideal of the level set is coisotropic, then `x ↦ Φ_x` is a homomorphism of Lie algebras
on `𝔫((t))`: the moment map is equivariant. -/
theorem affinePoisson_constraint_constraint_of_isCoisotropic
    (h : (affinePoisson b hκ hκs).IsCoisotropic (levelIdeal b κ 𝔫 A₀)) {x y : currentAlgebra k L}
    (hx : x ∈ 𝔫.baseChange k⸨X⸩) (hy : y ∈ 𝔫.baseChange k⸨X⸩) :
    affinePoisson b hκ hκs (constraint b κ A₀ x) (constraint b κ A₀ y) =
      constraint b κ A₀ ⁅x, y⁆ := by
  rw [affinePoisson_constraint_constraint, (isCoisotropic_levelIdeal_iff b hκ hκs
    (self_mem_levelSet κ 𝔫 A₀)).1 h x hx y hy, map_zero, add_zero]

/-- **Infinitesimal gauge transformations preserve the level set** exactly when its ideal is
coisotropic: for one, equivalently for every, connection `d + A dt` in the level set, the
first-order variations `x' + [A, x]` with `x ∈ 𝔫((t))` are tangent to the level set. -/
theorem isCoisotropic_levelIdeal_iff_add_mem_levelSet {A : currentAlgebra k L}
    (hA : A ∈ levelSet κ 𝔫 A₀) :
    (affinePoisson b hκ hκs).IsCoisotropic (levelIdeal b κ 𝔫 A₀) ↔
      ∀ x ∈ 𝔫.baseChange k⸨X⸩,
        A + (vectorFieldDerivation k L 1 x + ⁅A, x⁆) ∈ levelSet κ 𝔫 A₀ := by
  rw [isCoisotropic_levelIdeal_iff b hκ hκs hA]
  simp only [mem_levelSet_iff] at hA ⊢
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y hy ↦ ?_
  simp only [add_sub_right_comm, map_add, LinearMap.add_apply, hA y hy, zero_add]

/-- A function lies in the normalizer of the ideal of the level set exactly when its derivatives
along the Hamiltonian vector fields of the `H_x`, for `x ∈ 𝔫((t))`, lie in the ideal. -/
theorem mem_normalizer_levelIdeal_iff {g : LaurentCoordinateAlgebra ι k} :
    g ∈ (affinePoisson b hκ hκs).normalizer (levelIdeal b κ 𝔫 A₀) ↔
      ∀ x ∈ 𝔫.baseChange k⸨X⸩,
        affinePoisson b hκ hκs (hamiltonian b x) g ∈ levelIdeal b κ 𝔫 A₀ := by
  rw [levelIdeal_def, PoissonBracket.mem_normalizer_closure_span_iff _ fun g ↦
    (continuous_affinePoisson b hκ hκs).comp (.prodMk_right g)]
  simp

/-- **Functions in the normalizer are gauge invariant.** On the level set, a function in the
normalizer of the ideal does not change to first order under the infinitesimal gauge transformations
`x' + [A, x]` with `x ∈ 𝔫((t))`. -/
theorem evalFirstOrder_vectorFieldDerivation_add_lie_of_mem_normalizer
    {g : LaurentCoordinateAlgebra ι k}
    (hg : g ∈ (affinePoisson b hκ hκs).normalizer (levelIdeal b κ 𝔫 A₀)) {A x : currentAlgebra k L}
    (hA : A ∈ levelSet κ 𝔫 A₀) (hx : x ∈ 𝔫.baseChange k⸨X⸩) :
    evalFirstOrder b κ A (vectorFieldDerivation k L 1 x + ⁅A, x⁆) g =
      inl (evalConnection b κ A g) := by
  rw [evalFirstOrder_vectorFieldDerivation_add_lie b hκ hκs,
    evalConnection_eq_zero_of_mem_levelIdeal b hA
      ((mem_normalizer_levelIdeal_iff b hκ hκs).1 hg x hx), inr_zero, add_zero]

/-- The value of a class in the reduced algebra at a connection in the level set. -/
def evalReduced {A : currentAlgebra k L} (hA : A ∈ levelSet κ 𝔫 A₀) :
    (affinePoisson b hκ hκs).ReducedAlgebra (levelIdeal b κ 𝔫 A₀) →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ ((evalConnection b κ A).comp (Subalgebra.val _)) fun g hg ↦ by
    rw [AlgHom.comp_apply]
    exact evalConnection_eq_zero_of_mem_levelIdeal b hA
      ((affinePoisson b hκ hκs).mem_under_normalizer_iff.1 hg)

/-- The value of the class of a function is the value of the function. -/
@[simp]
theorem evalReduced_mk {A : currentAlgebra k L} (hA : A ∈ levelSet κ 𝔫 A₀)
    (g : (affinePoisson b hκ hκs).normalizer (levelIdeal b κ 𝔫 A₀)) :
    evalReduced b hκ hκs hA (Ideal.Quotient.mk _ g) = evalConnection b κ A g := by
  rw [evalReduced]
  -- `Ideal.Quotient.liftₐ` evaluates at a class through the underlying ring homomorphism.
  exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (Ideal.Quotient.lift_mk _ _ _)

/-- Evaluation of the reduced algebra at a connection in the level set is continuous, for any
topology on the coefficients. -/
theorem continuous_evalReduced [TopologicalSpace k] {A : currentAlgebra k L}
    (hA : A ∈ levelSet κ 𝔫 A₀) : Continuous (evalReduced b hκ hκs hA) := by
  have h : Continuous ((evalConnection b κ A).comp
      ((affinePoisson b hκ hκs).normalizer (levelIdeal b κ 𝔫 A₀)).val) := by
    rw [AlgHom.coe_comp, Subalgebra.coe_val]
    exact (continuous_evalConnection b κ A).comp continuous_subtypeVal
  rw [evalReduced, ← Ideal.Quotient.toAlgHom_liftA _ ⟨_, h⟩]
  exact ContinuousAlgHom.continuous _

/-- The reduced algebra of a level set is nonzero. -/
instance nontrivial_reducedAlgebra_levelIdeal [Nontrivial k] :
    Nontrivial ((affinePoisson b hκ hκs).ReducedAlgebra (levelIdeal b κ 𝔫 A₀)) :=
  (evalReduced b hκ hκs (self_mem_levelSet κ 𝔫 A₀) : _ →+* k).domain_nontrivial

/-- The reduced algebra of a level set is Hausdorff. -/
instance t2Space_reducedAlgebra_levelIdeal :
    T2Space ((affinePoisson b hκ hκs).ReducedAlgebra (levelIdeal b κ 𝔫 A₀)) :=
  PoissonBracket.t2Space_reducedAlgebra _ _ (isClosed_levelIdeal b κ 𝔫 A₀)

/-- The reduced Poisson bracket of a level set is jointly continuous. -/
theorem continuous_reduction_levelIdeal :
    Continuous fun p : (affinePoisson b hκ hκs).ReducedAlgebra (levelIdeal b κ 𝔫 A₀) ×
        (affinePoisson b hκ hκs).ReducedAlgebra (levelIdeal b κ 𝔫 A₀) ↦
      (affinePoisson b hκ hκs).reduction (levelIdeal b κ 𝔫 A₀) p.1 p.2 :=
  PoissonBracket.continuous_reduction _ _ (continuous_affinePoisson b hκ hκs)

end LevelIdeal

/-! ### Constant characters -/

section Constant

variable (b : Basis ι k L) {κ : LinearMap.BilinForm k L} (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)
  {𝔫 : LieSubalgebra k L} {f : L}

/-- **The constant levels with equivariant moment map.** The ideal of the level set through
`d + f dt`, for a constant `f ∈ L`, is coisotropic exactly when `𝔫` is isotropic for `κ` and
`κ(f, ·)` is a character of `𝔫`. -/
theorem isCoisotropic_levelIdeal_one_tmul_iff :
    (affinePoisson b hκ hκs).IsCoisotropic (levelIdeal b κ 𝔫 (1 ⊗ₜ f)) ↔
      ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, κ x y = 0 ∧ κ f ⁅x, y⁆ = 0 := by
  have hf (x y : L) : κ ⁅f, x⁆ y = κ f ⁅x, y⁆ := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hκ, neg_neg]
  rw [isCoisotropic_levelIdeal_iff b hκ hκs (self_mem_levelSet κ 𝔫 _)]
  refine ⟨fun h x hx y hy ↦ ⟨?_, ?_⟩, fun h x hx y hy ↦ ?_⟩
  · -- The currents `t ⊗ x` and `t⁻¹ ⊗ y` compute `κ(x, y)`.
    have h₁ := h _ (LieSubalgebra.tmul_mem_baseChange (HahnSeries.single 1 1) hx) _
      (LieSubalgebra.tmul_mem_baseChange (HahnSeries.single (-1) 1) hy)
    simpa [residueProductPairing_single_tmul_right] using h₁
  · -- The currents `1 ⊗ x` and `t⁻¹ ⊗ y` compute `κ(f, ⁅x, y⁆)`.
    have h₁ := h _ (LieSubalgebra.tmul_mem_baseChange (HahnSeries.single 0 1) hx) _
      (LieSubalgebra.tmul_mem_baseChange (HahnSeries.single (-1) 1) hy)
    simpa [residueProductPairing_single_tmul_right, hf] using h₁
  · rw [LieSubalgebra.mem_baseChange_iff] at hx hy
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      simp only [map_add, lie_add, LinearMap.add_apply] at hx hx' ⊢
      linear_combination hx + hx'
    | tmul s x =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' =>
        simp only [map_add, LinearMap.add_apply] at hy hy' ⊢
        linear_combination hy + hy'
      | tmul s' y =>
        have h₁ := h x x.property y y.property
        simp [LieAlgebra.ExtendScalars.bracket_tmul, hf, h₁]

end Constant

/-! ### The Drinfeld–Sokolov reduction -/

section DrinfeldSokolov

open _root_.LieAlgebra _root_.LieAlgebra.IsKilling

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] (b : (rootSystem H).Base) {κ : LinearMap.BilinForm K 𝔤}

/-- **The level set of the Drinfeld–Sokolov reduction.** For the positive nilradical `𝔫` and a
nondegenerate invariant form, the level set through `d + A₀ dt` consists of the connections
`d + A dt` with `A - A₀ ∈ 𝔟((t))`. -/
theorem mem_levelSet_positiveNilradical_iff (hκ : κ.lieInvariant 𝔤) (hκn : κ.SeparatingLeft)
    {A₀ A : currentAlgebra K 𝔤} :
    A ∈ levelSet κ (positiveNilradical H b) A₀ ↔
      A - A₀ ∈ (borelSubalgebra H b).toSubmodule.baseChange K⸨X⸩ := by
  rw [mem_levelSet_iff_sub_mem,
    (LinearMap.BilinForm.lieInvariant_flip hκ).orthogonal_positiveNilradical_eq_borelSubalgebra b
      (LinearMap.flip_separatingRight.2 hκn)]

/-- **The Drinfeld–Sokolov level set in terms of weights**: `d + A dt` lies in the level set through
`d + A₀ dt` exactly when `A - A₀` has nonnegative weight for the principal grading. -/
theorem mem_levelSet_iff_sub_mem_layer_zero (hκ : κ.lieInvariant 𝔤) (hκi : Function.Injective κ)
    {A₀ A : currentAlgebra K 𝔤} :
    A ∈ levelSet κ (positiveNilradical H b) A₀ ↔
      A - A₀ ∈ ((LieFiltration.ofEigenspaceAd K
        ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0).baseChange K⸨X⸩ := by
  rw [mem_levelSet_positiveNilradical_iff b hκ
      (LinearMap.separatingLeft_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot.2 hκi)),
    ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra]

variable (c : Basis ι K 𝔤) (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm) {f : 𝔤}

variable {b} in
/-- **The gradient current of an invariant function**: let `g` be a function on connections which
lies in the normalizer of the ideal of the level set through `d + A₀ dt`, so that on the level set
it is invariant under the infinitesimal gauge transformations by `𝔫((t))`. At a connection
`d + A dt` in the level set, the covariant derivative `X' + [A, X]` of its gradient current `X` has
nonnegative weight for the principal grading, that is, it has values in the Borel subalgebra. -/
theorem adConnection_gradientCurrent_mem_baseChange_layer_zero [Fintype ι] [DecidableEq ι]
    (hκi : Function.Injective κ) {A₀ : currentAlgebra K 𝔤} {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer (levelIdeal c κ (positiveNilradical H b) A₀))
    {A : currentAlgebra K 𝔤} (hA : A ∈ levelSet κ (positiveNilradical H b) A₀) :
    (vectorFieldDerivation K 𝔤 1).adConnection A (gradientCurrent c κ A g) ∈
      ((LieFiltration.ofEigenspaceAd K
        ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0).baseChange K⸨X⸩ := by
  rw [← add_sub_cancel_left A ((vectorFieldDerivation K 𝔤 1).adConnection A _),
    ← mem_levelSet_iff_sub_mem_layer_zero b hκ hκi, mem_levelSet_iff]
  intro x hx
  have h := congrArg snd
    (evalFirstOrder_vectorFieldDerivation_add_lie_of_mem_normalizer c hκ hκs hg hA hx)
  rw [snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent,
    ← LieDerivation.adConnection_apply, residueProductPairing_adConnection_left_eq_neg_swap hκ hκs,
    snd_inl, neg_eq_zero] at h
  rwa [add_sub_cancel_left]

/-- **The Drinfeld–Sokolov constraints are coisotropic.** If `f` is a sum of eigenvectors of
`ad 2ρ^∨` with integer eigenvalues at least `-2`, the ideal of the level set through `d + f dt` of
the moment map for `𝔫((t))` is coisotropic for the affine Poisson bracket. This applies to the
element `f` of a principal `sl₂` triple `(2ρ^∨, e, f)`, by
`IsSl2Triple.f_mem_ofEigenspaceAd_layer_neg_two`. -/
theorem isCoisotropic_levelIdeal_positiveNilradical
    (hf : f ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer (-2)) :
    (affinePoisson c hκ hκs).IsCoisotropic
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) := by
  refine (isCoisotropic_levelIdeal_one_tmul_iff c hκ hκs).2 fun x hx y hy ↦ ⟨?_, ?_⟩
  · exact hκ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b hx
      (positiveNilradical_le_borelSubalgebra H b hy)
  · -- `[x, f]` has weight at least `0`, so it lies in `𝔟`, which is orthogonal to `𝔫`.
    rw [hκs.eq, hκ, hκ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b hy,
      neg_zero]
    rw [← LieSubalgebra.mem_toSubmodule,
      ← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hx
    rw [← LieSubalgebra.mem_toSubmodule,
      ← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra]
    exact (LieFiltration.ofEigenspaceAd K _).lie_mem hx hf

variable (f)

/-- **The Drinfeld–Sokolov reduced algebra** at level `f`: the reduced algebra of the closed ideal
generated by the constraint functions `Φ_x` at `d + f dt`, for `x ∈ 𝔫((t))`. If `κ` is
nondegenerate, the zeros of this ideal are the connections `d + (f + v) dt` with `v ∈ 𝔟((t))`.

The Drinfeld–Sokolov reduction is the case of a principal `sl₂` triple `(2ρ^∨, e, f)`, where the
ideal is coisotropic (`TauCeti.CurrentAlgebra.isCoisotropic_levelIdeal_positiveNilradical`). For
other `f` this is the reduction at the level of `f`, whose ideal need not be coisotropic. -/
abbrev DrinfeldSokolovAlgebra : Type _ :=
  (affinePoisson c hκ hκs).ReducedAlgebra (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))

/-- **The Drinfeld–Sokolov Poisson bracket** at level `f`, the reduction of the affine Poisson
bracket. The Drinfeld–Sokolov reduction is the case of a principal `sl₂` triple `(2ρ^∨, e, f)`. -/
abbrev drinfeldSokolovPoisson : PoissonBracket K (DrinfeldSokolovAlgebra b c hκ hκs f) :=
  (affinePoisson c hκ hκs).reduction _

end DrinfeldSokolov

end TauCeti.CurrentAlgebra
