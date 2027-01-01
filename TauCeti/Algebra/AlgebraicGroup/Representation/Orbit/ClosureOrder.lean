/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosureOrder
import TauCeti.LinearAlgebra.SymmetricAlgebra.AffineRestriction
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.GradedAlgebra.Homogenization

/-!
# The closure order on orbits of vectors

Let `G = Spec H` be an affine group over a field `k` acting on a finite-dimensional
representation `M`, and let `TauCeti.Comodule.VectorOrbit k H M` be the set of rational orbits of
`G` in `M`. The orbit of `v` has a geometric image `Oᵥ` (`TauCeti.Comodule.VectorOrbit.image`):
the full topological image of the projective orbit morphism of the line through `(v, 1)` in the
projective completion `P(M × k)` of `M`. Both are defined in
`TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic`.

When `k` is algebraically closed and `G` is of finite type, distinct orbits have distinct images,
and even distinct closures. The *closure order* on orbits,

  `O ≤ O'` if and only if `O ⊆ closure O'`,

is therefore a partial order. An orbit lies strictly below another exactly when its vectors lie
in the boundary `closure O' \ O'`, and then it has strictly smaller dimension. Moreover, the
orbit of `w` lies below the orbit of `v` exactly when every polynomial function in `Sym(M*)` that
vanishes on every rational translate of `v` also vanishes at `w`. This is
deduced from the description of the closure of a projective orbit by homogeneous polynomials
(`TauCeti.Comodule.projectiveOrbitMap_mem_closure_range_iff`) by homogenizing polynomials on `M` and
restricting homogeneous polynomials on `M × k` to the affine chart `M × {1}`.

If an irreducible closed subset `Z ⊆ M`, for instance a subspace, meets only finitely many orbits,
then one of them contains `Z` in its closure. It is the greatest orbit that meets `Z`: the orbit of
a generic vector of `Z`.

Applied to the adjoint representation of `G` on its Lie algebra, this is the closure order on
adjoint orbits, in particular on nilpotent orbits.

## Main declarations

* `TauCeti.Comodule.VectorOrbit.image_injective`,
  `TauCeti.Comodule.VectorOrbit.closure_image_injective`: orbits are determined by their images,
  and even by the closures of their images.
* `TauCeti.Comodule.VectorOrbit.instPartialOrder`: the closure order.
* `TauCeti.Comodule.VectorOrbit.mk_le_mk_iff`, `TauCeti.Comodule.VectorOrbit.mk_lt_mk_iff`:
  the orbit of `w` lies below the orbit of `v` when `w` lies in the closure of the orbit of
  `v`, and strictly below when `w` lies in its boundary.
* `TauCeti.Comodule.VectorOrbit.strictMono_topologicalKrullDim_image`: strictly smaller orbits
  have strictly smaller dimension.
* `lift_eval_eq_zero_of_mk_le_mk_of_forall_lift_eval_basePointsRepresentation_eq_zero` in
  `TauCeti.Comodule.VectorOrbit`: polynomials vanishing on all rational translates of `v` vanish
  at every `w` with `mk w ≤ mk v`.
* `TauCeti.Comodule.VectorOrbit.mk_le_mk_iff_forall_lift_eval_eq_zero`: conversely, the closure
  order is cut out by these polynomials.
* `TauCeti.Comodule.VectorOrbit.mk_le_mk_zero_iff`: only the zero vector lies in the closure of the
  zero orbit.
* `Set.Finite.exists_isGreatest_image_vectorOrbit_mk_of_isPrime` and
  `Set.Finite.exists_isGreatest_image_vectorOrbit_mk`: among finitely many orbits meeting an
  irreducible closed subset, or a subspace, one is the greatest.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, §1.8.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §6.2.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Comodule

universe u

attribute [local instance] prodTrivial

namespace VectorOrbit

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **Orbits are determined by their images.** Two vectors have the same geometric orbit image
in `P(M × k)` exactly when they are rationally conjugate. -/
theorem image_injective : Function.Injective (image : VectorOrbit k H M → Set _) := by
  intro O O' h
  induction O using VectorOrbit.ind with | h v
  induction O' using VectorOrbit.ind with | h w
  rw [image_mk, image_mk, eq_comm, range_projectiveOrbitMap_eq_iff] at h
  obtain ⟨g, hg⟩ := exists_span_basePointsRepresentation_eq_of_mem_range _ _ _ _ h
  exact mk_eq_mk_iff.mpr ⟨g, basePointsRepresentation_eq_of_span_eq hg⟩

/-- **Orbits are determined by their closures.** Two rational orbits whose geometric images
have the same closure in `P(M × k)` are equal. -/
theorem closure_image_injective :
    Function.Injective fun O : VectorOrbit k H M ↦ closure O.image := by
  intro O O' h
  induction O using VectorOrbit.ind with | h v
  induction O' using VectorOrbit.ind with | h w
  simp only [image_mk] at h
  refine image_injective ?_
  rw [image_mk, image_mk]
  refine (range_projectiveOrbitMap_eq_of_mem_closure_of_mem_closure _ _ ?_ ?_).symm
  · exact h ▸ subset_closure (Set.mem_range_self _)
  · exact h.symm ▸ subset_closure (Set.mem_range_self _)

/-- The **closure order** on rational orbits: `O ≤ O'` when `O` lies in the closure of `O'`.
Equivalently, the closure of `O` lies in the closure of `O'`. -/
noncomputable instance instPartialOrder : PartialOrder (VectorOrbit k H M) :=
  PartialOrder.lift _ closure_image_injective

/-- In the closure order, `O ≤ O'` exactly when the closure of `O` lies in that of `O'`. -/
theorem le_iff_closure_image_subset {O O' : VectorOrbit k H M} :
    O ≤ O' ↔ closure O.image ⊆ closure O'.image :=
  Iff.rfl

/-- In the closure order, `O ≤ O'` exactly when `O` lies in the closure of `O'`. -/
theorem le_iff_image_subset_closure {O O' : VectorOrbit k H M} :
    O ≤ O' ↔ O.image ⊆ closure O'.image :=
  isClosed_closure.closure_subset_iff

/-- The orbit of `w` lies below the orbit of `v` exactly when the line through `(w, 1)` lies in
the closure of the orbit of `v`. -/
theorem mk_le_mk_iff {v w : M} :
    (mk w : VectorOrbit k H M) ≤ mk v ↔
      projectiveOrbitMap (H := H) ((w, 1) : M × k) (Module.isUnimodular_mk_one w)
          (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
        closure (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
          (Module.isUnimodular_mk_one v))) := by
  rw [le_iff_image_subset_closure, image_mk, image_mk]
  exact range_projectiveOrbitMap_subset_closure_iff _ _ _ _

/-- The orbit of `w` lies strictly below the orbit of `v` exactly when the line through `(w, 1)`
lies in the boundary of the orbit of `v`. -/
theorem mk_lt_mk_iff {v w : M} :
    (mk w : VectorOrbit k H M) < mk v ↔
      projectiveOrbitMap (H := H) ((w, 1) : M × k) (Module.isUnimodular_mk_one w)
          (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
        closure (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
          (Module.isUnimodular_mk_one v))) \
          Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
            (Module.isUnimodular_mk_one v)) := by
  rw [lt_iff_le_and_ne, mk_le_mk_iff, Ne, ← image_injective.eq_iff, image_mk, image_mk,
    range_projectiveOrbitMap_eq_iff, Set.mem_sdiff]

/-- **Strictly smaller orbits have strictly smaller dimension.** -/
theorem strictMono_topologicalKrullDim_image :
    StrictMono fun O : VectorOrbit k H M ↦ topologicalKrullDim O.image := by
  intro O O' h
  induction O using VectorOrbit.ind with | h w
  induction O' using VectorOrbit.ind with | h v
  beta_reduce
  rw [image_mk, image_mk]
  exact Comodule.topologicalKrullDim_range_projectiveOrbitMap_lt _ _ (mk_lt_mk_iff.mp h)

/-- **Polynomials vanishing on a rational orbit vanish on its closure.** Over an algebraically
closed field, if the rational orbit of `w` lies in the closure of the rational orbit of `v`, and a
polynomial `p ∈ Sym(M*)` vanishes on `g • v` for every rational point `g ∈ G(k)`, then `p` vanishes
at `w`. -/
theorem lift_eval_eq_zero_of_mk_le_mk_of_forall_lift_eval_basePointsRepresentation_eq_zero
    {v w : M} (h : (mk w : VectorOrbit k H M) ≤ mk v)
    {p : SymmetricAlgebra k (Module.Dual k M)}
    (hp : ∀ g : WithConv (H →ₐ[k] k),
      SymmetricAlgebra.lift (Module.Dual.eval k M (basePointsRepresentation M g v)) p = 0) :
    SymmetricAlgebra.lift (Module.Dual.eval k M w) p = 0 := by
  -- Homogenize `p` against the trivial projective coordinate on `M × k`.
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k))
  obtain ⟨d, P, hP, hPeval⟩ :=
    TauCeti.GradedAlgebra.exists_mem_grade_and_forall_map_eq_of_mem_one 𝒜
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ (LinearMap.snd k M k))
      (SymmetricAlgebra.map k (LinearMap.fst k M k).dualMap p)
  have heval (u : M) :
      SymmetricAlgebra.lift (Module.Dual.eval k (M × k) (u, 1)) P =
        SymmetricAlgebra.lift (Module.Dual.eval k M u) p := by
    exact (hPeval (SymmetricAlgebra.lift (Module.Dual.eval k (M × k) (u, 1))).toRingHom
      (by simp)).trans (SymmetricAlgebra.lift_eval_map_dualMap k (LinearMap.fst k M k) (u, 1) p)
  rw [← heval]
  refine (projectiveOrbitMap_mem_closure_range_iff ((v, 1) : M × k) (Module.isUnimodular_mk_one v)
    (w, 1) (Module.isUnimodular_mk_one w)).mp (mk_le_mk_iff.mp h) d P hP fun g ↦ ?_
  rw [basePointsRepresentation_prodTrivial, heval, hp g]

/-- **The closure order is cut out by polynomials.** Over an algebraically closed field, the
rational orbit of `w` lies below the rational orbit of `v` exactly when every polynomial
`p ∈ Sym(M*)` vanishing on all rational translates `g • v` also vanishes at `w`. -/
theorem mk_le_mk_iff_forall_lift_eval_eq_zero {v w : M} :
    (mk w : VectorOrbit k H M) ≤ mk v ↔
      ∀ p : SymmetricAlgebra k (Module.Dual k M),
        (∀ g : WithConv (H →ₐ[k] k),
          SymmetricAlgebra.lift (Module.Dual.eval k M (basePointsRepresentation M g v)) p = 0) →
        SymmetricAlgebra.lift (Module.Dual.eval k M w) p = 0 := by
  refine ⟨fun h _ hp ↦
    lift_eval_eq_zero_of_mk_le_mk_of_forall_lift_eval_basePointsRepresentation_eq_zero h hp,
    fun h ↦ ?_⟩
  -- Restriction of polynomial functions on `M × k` to the affine chart `M × {1}`.
  let D := SymmetricAlgebra.affineComap ((0, 1) : M × k) (LinearMap.inl k M k)
  have hD (u : M) (P : SymmetricAlgebra k (Module.Dual k (M × k))) :
      SymmetricAlgebra.lift (Module.Dual.eval k M u) (D P) =
        SymmetricAlgebra.lift (Module.Dual.eval k (M × k) (u, 1)) P := by
    simp [D]
  -- A polynomial vanishing on the orbit of `(v, 1)` dehomogenizes to one vanishing on that of `v`.
  refine mk_le_mk_iff.mpr <| (projectiveOrbitMap_mem_closure_range_iff _ _ _ _).mpr
    fun _ P _ hP ↦ ?_
  rw [← hD]
  exact h _ fun g ↦ by rw [hD, ← basePointsRepresentation_prodTrivial, hP g]

/-- The orbit of `w` lies in the closure of the zero orbit only if `w = 0`. -/
@[simp]
theorem mk_le_mk_zero_iff {w : M} : (mk w : VectorOrbit k H M) ≤ mk 0 ↔ w = 0 := by
  refine ⟨fun h ↦ (Module.forall_dual_apply_eq_zero_iff k w).mp fun φ ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  -- Linear forms vanish on the zero orbit.
  simpa using mk_le_mk_iff_forall_lift_eval_eq_zero.mp h (SymmetricAlgebra.ι k _ φ) (by simp)

/-- An orbit that is dense in the projective completion of the representation is the greatest
orbit. -/
theorem isTop_mk_of_closure_range_projectiveOrbitMap_eq_univ {v : M}
    (h : closure (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v))) = Set.univ) : IsTop (mk v : VectorOrbit k H M) := by
  intro O
  induction O using VectorOrbit.ind with | h w
  exact mk_le_mk_iff.mpr (h ▸ Set.mem_univ _)

/-- **The generic orbit of an irreducible closed subset.** Let `P` be a prime ideal of polynomial
functions on a representation. If the common zeros of `P` meet only finitely many rational orbits,
then one of them is the greatest in the closure order: it contains a zero of `P`, and its closure
contains all of them. The zero locus of `P` need not be stable under the group. -/
theorem _root_.Set.Finite.exists_isGreatest_image_vectorOrbit_mk_of_isPrime
    {P : Ideal (SymmetricAlgebra k (Module.Dual k M))} [P.IsPrime]
    (hP : ((mk : M → VectorOrbit k H M) ''
      {v | P ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) : _ →+* k)}).Finite) :
    ∃ O : VectorOrbit k H M, IsGreatest
      (mk '' {v | P ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) : _ →+* k)})
      O := by
  set Z := {v : M | P ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) : _ →+* k)}
  by_contra! hO
  -- Each orbit meeting `Z` has a polynomial that vanishes on it, but does not lie in `P`.
  have key : ∀ O ∈ (mk : M → VectorOrbit k H M) '' Z, ∃ p : SymmetricAlgebra k (Module.Dual k M),
      (∀ v, mk v = O → SymmetricAlgebra.lift (Module.Dual.eval k M v) p = 0) ∧ p ∉ P := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hle⟩ : ∃ O ∈ (mk : M → VectorOrbit k H M) '' Z, ¬O ≤ mk v := by
      simpa [IsGreatest, upperBounds, Set.mem_image_of_mem mk hv] using hO (mk v)
    rw [mk_le_mk_iff_forall_lift_eval_eq_zero] at hle
    push Not at hle
    obtain ⟨p, hp, hpw⟩ := hle
    refine ⟨p, fun u hu ↦ ?_, fun hpP ↦ hpw (hw hpP)⟩
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.mp hu.symm
    exact hp g
  choose! p hp hpP using key
  -- The product of these polynomials vanishes on `Z`, so it lies in the radical of `P`, which is
  -- `P`; but no factor does.
  have hprod : ∏ O ∈ hP.toFinset, p O ∈ P.radical := by
    refine (mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k) _ _).mpr fun f hf ↦ ?_
    obtain ⟨v, rfl⟩ := SymmetricAlgebra.exists_eq_lift_eval f
    rw [map_prod]
    exact Finset.prod_eq_zero (hP.mem_toFinset.mpr (Set.mem_image_of_mem mk hf))
      (hp _ (Set.mem_image_of_mem mk hf) _ rfl)
  rw [Ideal.IsPrime.radical ‹_›, Ideal.IsPrime.prod_mem_iff] at hprod
  obtain ⟨O, hO', hpO⟩ := hprod
  exact hpP O (hP.mem_toFinset.mp hO') hpO

/-- **The generic orbit of a subspace.** If a subspace `W` of a representation meets only finitely
many rational orbits, then one of them is the greatest in the closure order: it meets `W`, and its
closure contains `W`. The subspace need not be stable under the group. -/
theorem _root_.Set.Finite.exists_isGreatest_image_vectorOrbit_mk {W : Submodule k M}
    (hW : ((mk : M → VectorOrbit k H M) '' W).Finite) :
    ∃ O : VectorOrbit k H M, IsGreatest (mk '' (W : Set M)) O := by
  -- `W` is the zero locus of the prime ideal of polynomial functions vanishing on it.
  let P := RingHom.ker (SymmetricAlgebra.map k W.subtype.dualMap).toRingHom
  have hPW : (W : Set M) =
      {v | P ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) : _ →+* k)} := by
    ext v
    refine ⟨fun hv p hp ↦ ?_, fun hv ↦ ?_⟩
    · have hp0 : SymmetricAlgebra.map k W.subtype.dualMap p = 0 := hp
      simpa [hp0] using (SymmetricAlgebra.lift_eval_map_dualMap k W.subtype ⟨v, hv⟩ p).symm
    · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp fun φ hφ ↦ ?_
      have h0 : W.subtype.dualMap φ = 0 :=
        LinearMap.ext fun w ↦ (Submodule.mem_dualAnnihilator φ).mp hφ w w.property
      have hφP : SymmetricAlgebra.ι k _ φ ∈ P := by simp [P, RingHom.mem_ker, h0]
      simpa using hv hφP
  have : P.IsPrime := RingHom.ker_isPrime _
  rw [hPW] at hW ⊢
  exact hW.exists_isGreatest_image_vectorOrbit_mk_of_isPrime

end VectorOrbit

end TauCeti.Comodule
