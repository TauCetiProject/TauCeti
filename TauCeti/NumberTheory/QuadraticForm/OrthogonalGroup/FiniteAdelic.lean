/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.NumberTheory.QuadraticForm.OrthogonalGroup.CompactOpen
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Projection
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Right
public import TauCeti.Topology.Algebra.RestrictedProduct.Map

/-!
# Finite adelic orthogonal, special orthogonal, and Spin groups

Let `Q` be a quadratic form on a finite-dimensional rational vector space `V`, and let `U` be a
compatible family of compact-open reference subgroups of the local orthogonal and Spin groups
(`TauCeti.QuadraticMap.OrthogonalCompactOpens`). This file forms the three finite adelic point
groups `O(V)(𝔸_f)`, `SO(V)(𝔸_f)` and `Spin(V)(𝔸_f)`: the restricted products over the primes of
the local groups of `Q ⊗ ℚ_p` relative to `U`, the special orthogonal reference subgroups being the
ones derived from the orthogonal family. These are the finite adelic groups of the quadratic space
when the reference subgroups are the stabilisers of a fixed lattice at almost every prime, as for
the integral tuples (`TauCeti.QuadraticMap.OrthogonalCompactOpens.integral`). For a general tuple
the restricted products depend on `U` and can be smaller. The notation below is relative to `U`.

Every reference subgroup is open, so each of the three restricted products is a Hausdorff
topological group for its restricted-product topology, and the orthogonal and Spin ones are
locally compact because their reference subgroups are compact. The local topologies are the
canonical ones on linear automorphisms and on the Clifford algebra, so the compactness and
openness recorded in `U` are statements about these adelic groups.

The local projections `Spin(V_p) → SO(V_p) → O(V_p)` carry the reference subgroups into one
another at every prime, so they assemble into continuous componentwise homomorphisms of finite
adelic groups. The map `SO(V)(𝔸_f) → O(V)(𝔸_f)` is injective, and its image is exactly the
finite adelic isometries whose every component has determinant one: a proper isometry lying in
`U_p^O` lies in the derived subgroup `U_p^{SO}` by definition, so no integrality is lost. For a
nondegenerate form on a nonzero space, the kernel of `Spin(V)(𝔸_f) → SO(V)(𝔸_f)` consists of the
finite adeles whose every component is `1` or `-1`.

Local isometries `Q ⊗ ℚ_p ≃ Q' ⊗ ℚ_p` which carry the reference subgroups onto one another at
almost every prime identify the finite adelic groups of `Q` and `Q'` through
`TauCeti.restrictedProductCongrRight`, and these identifications intertwine the componentwise
projections `Spin → SO → O`.

## Main definitions

* `TauCeti.QuadraticMap.OrthogonalCompactOpens.finiteAdelicOrthogonal`,
  `TauCeti.QuadraticMap.OrthogonalCompactOpens.finiteAdelicSpecialOrthogonal`,
  `TauCeti.QuadraticMap.OrthogonalCompactOpens.finiteAdelicSpin`: the finite adelic point groups.
* `TauCeti.QuadraticMap.OrthogonalCompactOpens.finiteAdelicSpinToSpecialOrthogonal` and
  `TauCeti.QuadraticMap.OrthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal`: the
  componentwise projections.

## Main results

* `OrthogonalCompactOpens.mem_range_finiteAdelicSpecialOrthogonalToOrthogonal_iff`: the image of
  adelic `SO` in adelic `O` is cut out by the determinant at every prime.
* `OrthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal_mem_integralSubgroup_iff`: an
  element of adelic `SO` is everywhere integral exactly when its image in adelic `O` is.
* `OrthogonalCompactOpens.mem_ker_finiteAdelicSpinToSpecialOrthogonal_iff`: the kernel of adelic
  `Spin → SO` is the componentwise `±1`.
* `OrthogonalCompactOpens.restrictedProductCongrRight_finiteAdelicSpinToSpecialOrthogonal` and
  `OrthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal_restrictedProductCongrRight`:
  local isometric transport commutes with the componentwise projections.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §101.
* A. Weil, *Adeles and Algebraic Groups* (1982), Chapter I.
-/

public section

namespace TauCeti
namespace QuadraticMap

open _root_.QuadraticMap
open scoped RestrictedProduct TensorProduct

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace OrthogonalCompactOpens

variable {Q : QuadraticForm ℚ V} (U : OrthogonalCompactOpens Q)

/-! ### The three finite adelic groups -/

/-- The finite adelic orthogonal group of the tuple `U`: the restricted product of the local
orthogonal groups `O(V_p)` relative to the reference subgroups `U.orthogonal p`. It is `O(V)(𝔸_f)`
when these are the stabilisers of a fixed lattice at almost every prime, and can be smaller for a
general tuple. -/
abbrev finiteAdelicOrthogonal : Type _ :=
  RestrictedProductGroup U.orthogonal

/-- The finite adelic special orthogonal group of the tuple `U`: the restricted product of the local
special orthogonal groups relative to the derived reference subgroups `U.specialOrthogonal p`. It
is `SO(V)(𝔸_f)` under the condition stated for `finiteAdelicOrthogonal`. -/
abbrev finiteAdelicSpecialOrthogonal : Type _ :=
  RestrictedProductGroup U.specialOrthogonal

/-- The finite adelic Spin group of the tuple `U`: the restricted product of the local Spin groups
relative to the reference subgroups `U.spin p`. It is `Spin(V)(𝔸_f)` when these are the integral
Spin subgroups of a fixed lattice at almost every prime, and can be smaller for a general tuple. -/
abbrev finiteAdelicSpin : Type _ :=
  RestrictedProductGroup U.spin

/-! ### Topology -/

/-- The orthogonal reference subgroups are open, which makes the finite adelic orthogonal group a
topological group. -/
instance factIsOpenOrthogonal :
    Fact (∀ p : Nat.Primes,
      IsOpen (U.orthogonal p : Set (orthogonalGroup (Q.baseChange ℚ_[p])))) :=
  ⟨U.isOpen_orthogonal⟩

/-- The special orthogonal reference subgroups are open, which makes the finite adelic special
orthogonal group a topological group. -/
instance factIsOpenSpecialOrthogonal :
    Fact (∀ p : Nat.Primes, IsOpen (U.specialOrthogonal p :
      Set (specialOrthogonalGroup (Q.baseChange ℚ_[p])))) :=
  ⟨U.isOpen_specialOrthogonal⟩

/-- The Spin reference subgroups are open, which makes the finite adelic Spin group a topological
group. -/
instance factIsOpenSpin :
    Fact (∀ p : Nat.Primes, IsOpen (U.spin p : Set (spinGroup (Q.baseChange ℚ_[p])))) :=
  ⟨U.isOpen_spin⟩

/-- The orthogonal reference subgroups are compact spaces. -/
instance compactSpace_orthogonal (p : Nat.Primes) : CompactSpace (U.orthogonal p) :=
  isCompact_iff_compactSpace.mp (U.isCompact_orthogonal p)

/-- The Spin reference subgroups are compact spaces. -/
instance compactSpace_spin (p : Nat.Primes) : CompactSpace (U.spin p) :=
  isCompact_iff_compactSpace.mp (U.isCompact_spin p)

/-! ### The componentwise projections -/

/-- The componentwise projection `Spin(V)(𝔸_f) → SO(V)(𝔸_f)`, assembled from the local Spin
projections, which carry `U.spin p` into the derived subgroup `U.specialOrthogonal p`. -/
def finiteAdelicSpinToSpecialOrthogonal :
    U.finiteAdelicSpin →* U.finiteAdelicSpecialOrthogonal :=
  restrictedProductMapOfForall U.spin U.specialOrthogonal
    (fun p ↦ CliffordAlgebra.spinToSpecialOrthogonal (Q.baseChange ℚ_[p]))
    U.mapsTo_specialOrthogonal

/-- The adelic Spin projection is the local Spin projection at every prime. -/
@[simp]
theorem finiteAdelicSpinToSpecialOrthogonal_apply (x : U.finiteAdelicSpin) (p : Nat.Primes) :
    U.finiteAdelicSpinToSpecialOrthogonal x p =
      CliffordAlgebra.spinToSpecialOrthogonal (Q.baseChange ℚ_[p]) (x p) :=
  restrictedProductMapOfForall_apply _ _ _ _ x p

/-- The adelic Spin projection is continuous. -/
theorem continuous_finiteAdelicSpinToSpecialOrthogonal [FiniteDimensional ℚ V] :
    Continuous U.finiteAdelicSpinToSpecialOrthogonal :=
  continuous_restrictedProductMapOfForall _ _ _ _
    fun p : Nat.Primes ↦ CliffordAlgebra.continuous_spinToSpecialOrthogonal (Q.baseChange ℚ_[p])

/-- The componentwise inclusion `SO(V)(𝔸_f) → O(V)(𝔸_f)`. It is well defined because the special
orthogonal reference subgroups are the preimages of the orthogonal ones. -/
def finiteAdelicSpecialOrthogonalToOrthogonal :
    U.finiteAdelicSpecialOrthogonal →* U.finiteAdelicOrthogonal :=
  restrictedProductMapOfForall U.specialOrthogonal U.orthogonal
    (fun p ↦ specialOrthogonalToOrthogonal (Q.baseChange ℚ_[p]))
    (fun p _ hg ↦ (U.mem_specialOrthogonal_iff p _).mp hg)

/-- The adelic inclusion of `SO` into `O` is the local inclusion at every prime. -/
@[simp]
theorem finiteAdelicSpecialOrthogonalToOrthogonal_apply (x : U.finiteAdelicSpecialOrthogonal)
    (p : Nat.Primes) :
    U.finiteAdelicSpecialOrthogonalToOrthogonal x p =
      specialOrthogonalToOrthogonal (Q.baseChange ℚ_[p]) (x p) :=
  restrictedProductMapOfForall_apply _ _ _ _ x p

/-- The adelic inclusion of `SO` into `O` is continuous. -/
theorem continuous_finiteAdelicSpecialOrthogonalToOrthogonal :
    Continuous U.finiteAdelicSpecialOrthogonalToOrthogonal :=
  continuous_restrictedProductMapOfForall _ _ _ _
    fun p : Nat.Primes ↦ continuous_specialOrthogonalToOrthogonal (Q.baseChange ℚ_[p])

/-- The adelic inclusion of `SO` into `O` is injective. -/
theorem finiteAdelicSpecialOrthogonalToOrthogonal_injective :
    Function.Injective U.finiteAdelicSpecialOrthogonalToOrthogonal := by
  intro x y h
  ext p : 1
  apply specialOrthogonalToOrthogonal_injective
  rw [← finiteAdelicSpecialOrthogonalToOrthogonal_apply,
    ← finiteAdelicSpecialOrthogonalToOrthogonal_apply, h]

/-- An element of `SO(V)(𝔸_f)` is everywhere integral exactly when its image in `O(V)(𝔸_f)` is,
since the special orthogonal reference subgroups are the preimages of the orthogonal ones. Not a
`simp` lemma: `simp` proves it componentwise from `mem_integralSubgroup`. -/
theorem finiteAdelicSpecialOrthogonalToOrthogonal_mem_integralSubgroup_iff
    (x : U.finiteAdelicSpecialOrthogonal) :
    U.finiteAdelicSpecialOrthogonalToOrthogonal x ∈ integralSubgroup U.orthogonal ↔
      x ∈ integralSubgroup U.specialOrthogonal := by
  simp only [mem_integralSubgroup, finiteAdelicSpecialOrthogonalToOrthogonal_apply,
    mem_specialOrthogonal_iff]

/-- A finite adelic isometry comes from the finite adelic special orthogonal group exactly when
each of its components has determinant one. The derived reference subgroups make this exact:
a proper local isometry in `U.orthogonal p` lies in `U.specialOrthogonal p`. -/
theorem mem_range_finiteAdelicSpecialOrthogonalToOrthogonal_iff (x : U.finiteAdelicOrthogonal) :
    x ∈ U.finiteAdelicSpecialOrthogonalToOrthogonal.range ↔
      ∀ p : Nat.Primes, x p ∈ specialOrthogonalWithin (Q.baseChange ℚ_[p]) := by
  constructor
  · rintro ⟨y, rfl⟩ p
    rw [finiteAdelicSpecialOrthogonalToOrthogonal_apply,
      ← range_specialOrthogonalToOrthogonal]
    exact ⟨y p, rfl⟩
  · intro hx
    simp_rw [← range_specialOrthogonalToOrthogonal, MonoidHom.mem_range] at hx
    choose y hy using hx
    refine ⟨⟨y, ?_⟩, ?_⟩
    · filter_upwards [x.property] with p hp
      rw [SetLike.mem_coe, mem_specialOrthogonal_iff, hy p]
      exact hp
    · ext p : 1
      exact (U.finiteAdelicSpecialOrthogonalToOrthogonal_apply _ p).trans (hy p)

/-- For a nondegenerate form, a finite adelic Spin element projects to the
identity of `SO(V)(𝔸_f)` exactly when each of its components is `1` or `-1` in the local Clifford
algebra. -/
theorem mem_ker_finiteAdelicSpinToSpecialOrthogonal_iff [FiniteDimensional ℚ V]
    (hQ : Q.Nondegenerate)
    (x : U.finiteAdelicSpin) :
    x ∈ U.finiteAdelicSpinToSpecialOrthogonal.ker ↔
      ∀ p : Nat.Primes,
        ((x p : spinGroup (Q.baseChange ℚ_[p])) : CliffordAlgebra (Q.baseChange ℚ_[p])) = 1 ∨
          ((x p : spinGroup (Q.baseChange ℚ_[p])) : CliffordAlgebra (Q.baseChange ℚ_[p])) = -1 := by
  rw [MonoidHom.mem_ker, RestrictedProduct.ext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [finiteAdelicSpinToSpecialOrthogonal_apply, RestrictedProduct.one_apply,
    ← MonoidHom.mem_ker]
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Subsingleton (ℚ_[p] ⊗[ℚ] V) := inferInstance
    have hx : x p = 1 :=
      (CliffordAlgebra.spinToSpecialOrthogonal_bijective_of_subsingleton
        (Q.baseChange ℚ_[p])).injective (Subsingleton.elim _ _)
    simp only [hx, OneMemClass.coe_one, true_or, iff_true]
    exact Subsingleton.elim _ _
  have : Nontrivial (ℚ_[p] ⊗[ℚ] V) := Module.nontrivial_of_finrank_pos <| by
    rw [Module.finrank_baseChange]
    exact Module.finrank_pos
  have hQp : (Q.baseChange ℚ_[p]).Nondegenerate := _root_.QuadraticForm.Nondegenerate.baseChange hQ
  refine (CliffordAlgebra.mem_ker_spinToSpecialOrthogonal_iff _ hQp _).trans ?_
  constructor
  · rintro (hx | hx)
    · left
      simp only [hx, OneMemClass.coe_one]
    · right
      simp only [hx, CliffordAlgebra.spinGroup.coe_negOne]
  · rintro (hx | hx)
    · left
      apply Subtype.ext
      simpa only [OneMemClass.coe_one] using hx
    · right
      apply Subtype.ext
      simpa only [CliffordAlgebra.spinGroup.coe_negOne] using hx

/-! ### Transport along local isometries -/

section Congr

open Filter

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {Q' : QuadraticForm ℚ W}
  (U' : OrthogonalCompactOpens Q')
  (e : ∀ p : Nat.Primes, (Q.baseChange ℚ_[p]).IsometryEquiv (Q'.baseChange ℚ_[p]))

/-- Local isometric transport of finite adelic points intertwines the adelic Spin projections. -/
@[simp]
theorem restrictedProductCongrRight_finiteAdelicSpinToSpecialOrthogonal
    (hs : ∀ᶠ p in cofinite, Set.BijOn (e p).spinGroupEquiv (U.spin p) (U'.spin p))
    (hso : ∀ᶠ p in cofinite, Set.BijOn (e p).specialOrthogonalGroupCongr
      (U.specialOrthogonal p) (U'.specialOrthogonal p))
    (x : U.finiteAdelicSpin) :
    restrictedProductCongrRight U.specialOrthogonal U'.specialOrthogonal
        (fun p ↦ (e p).specialOrthogonalGroupCongr) hso
        (U.finiteAdelicSpinToSpecialOrthogonal x) =
      U'.finiteAdelicSpinToSpecialOrthogonal
        (restrictedProductCongrRight U.spin U'.spin (fun p ↦ (e p).spinGroupEquiv) hs x) := by
  ext p : 1
  simp only [restrictedProductCongrRight_apply, finiteAdelicSpinToSpecialOrthogonal_apply]
  exact (e p).specialOrthogonalGroupCongr_spinToSpecialOrthogonal (x p)

/-- Local isometric transport of finite adelic points intertwines the adelic inclusions of `SO`
into `O`. -/
@[simp]
theorem finiteAdelicSpecialOrthogonalToOrthogonal_restrictedProductCongrRight
    (he : ∀ᶠ p in cofinite, Set.BijOn (e p).orthogonalGroupCongr
      (U.orthogonal p) (U'.orthogonal p))
    (hso : ∀ᶠ p in cofinite, Set.BijOn (e p).specialOrthogonalGroupCongr
      (U.specialOrthogonal p) (U'.specialOrthogonal p))
    (g : U.finiteAdelicSpecialOrthogonal) :
    U'.finiteAdelicSpecialOrthogonalToOrthogonal
        (restrictedProductCongrRight U.specialOrthogonal U'.specialOrthogonal
          (fun p ↦ (e p).specialOrthogonalGroupCongr) hso g) =
      restrictedProductCongrRight U.orthogonal U'.orthogonal
        (fun p ↦ (e p).orthogonalGroupCongr) he
        (U.finiteAdelicSpecialOrthogonalToOrthogonal g) := by
  ext p : 1
  simp only [restrictedProductCongrRight_apply, finiteAdelicSpecialOrthogonalToOrthogonal_apply]
  exact (e p).specialOrthogonalToOrthogonal_specialOrthogonalGroupCongr (g p)

end Congr

end OrthogonalCompactOpens

end

end QuadraticMap
end TauCeti
