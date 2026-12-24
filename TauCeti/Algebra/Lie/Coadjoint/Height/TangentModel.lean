/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height

/-!
# The height Hessian on the tangent model of a coadjoint orbit

Let `L` be a Lie algebra with an invariant bilinear form `B`, let `p, X ∈ L` with `⁅X, p⁆ = 0`,
and let `ν = B p`. The height Hessian `h_(p,X)(A, C) = -B(⁅A, p⁆, ⁅C, X⁆)`
(`LinearMap.BilinForm.heightHessian`) has polar form `2 h_(p,X)`
(`LinearMap.BilinForm.polar_toQuadraticMap_heightHessian`), and the stabilizer `L_ν` of `ν` lies
in the radical of its quadratic form
(`LinearMap.BilinForm.lieAnnihilator_le_radical_toQuadraticMap_heightHessian`). So the Hessian
descends to a quadratic form on the algebraic tangent model `L ⧸ L_ν` of the coadjoint orbit
through `ν` (`LinearMap.BilinForm.liftHeightHessian`), the Hessian of the height `f_X` at `p` read
in the quotient coordinates `[A] ↦ ⁅A, p⁆`, with the same indices of inertia
(`LinearMap.BilinForm.sigNeg_liftHeightHessian`, `LinearMap.BilinForm.sigPos_liftHeightHessian`).

In a root-plane decomposition (`TauCeti.IsRootPlaneDecomposition B t α E J`) and for a separating
form, the stabilizer of `ν = B p`, `p ∈ t`, is `t` together with the planes with `α_i(p) = 0`
(`TauCeti.IsRootPlaneDecomposition.lieAnnihilator_eq`), so the orbit has dimension
`dim (L ⧸ L_ν) = ∑ {dim E_i | α_i(p) ≠ 0}`
(`TauCeti.IsRootPlaneDecomposition.finrank_quotient_lieAnnihilator`). The descended Hessian has
nullity `∑ {dim E_i | α_i(p) ≠ 0, α_i(X) = 0}`
(`TauCeti.IsRootPlaneDecomposition.finrank_radical_liftHeightHessian`), so, when all planes are
nonzero, it is nondegenerate exactly when `α_i(X) ≠ 0` for every plane with `α_i(p) ≠ 0`
(`TauCeti.IsRootPlaneDecomposition.nondegenerate_liftHeightHessian_iff`).

The map `u ↦ [∑ u_i]` from the product of the planes `E_i` with `α_i(p) ≠ 0` to `L ⧸ L_ν` is a
linear isomorphism (`TauCeti.IsRootPlaneDecomposition.tangentModelEquiv`). In it the KKS form has
no cross terms between distinct planes, `ω_ν(u, v) = ∑ α_i(p) B(J_i u_i, v_i)`
(`TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv`), and against the rotation
`(sign(α_i(p)) J_i u_i)_i` it is `∑ |α_i(p)| B(u_i, u_i)`, positive for `u ≠ 0`
(`TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv_sign_smul`,
`TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv_sign_smul_pos`). Injectivity follows
from that positivity, surjectivity from the dimension count.

These are statements about the algebraic tangent model `L ⧸ L_ν` and its Hessian quadratic form;
comparing them with the Hessian of the height on the orbit as a manifold needs a chart of the
orbit whose differential is the quotient coordinate.

## Main definitions

* `LinearMap.BilinForm.liftHeightHessian`: the height Hessian on the tangent model `L ⧸ L_ν`.
* `TauCeti.IsRootPlaneDecomposition.tangentModelEquiv`: the identification of the product of the
  planes `E_i` with `α_i(p) ≠ 0` with the tangent model `L ⧸ L_ν`.

## Main results

* `LinearMap.BilinForm.lieAnnihilator_le_radical_toQuadraticMap_heightHessian`: the height
  Hessian descends to the tangent model `L ⧸ L_ν`.
* `LinearMap.BilinForm.sigPos_liftHeightHessian`, `LinearMap.BilinForm.sigNeg_liftHeightHessian`:
  the descent preserves both indices of inertia.
* `TauCeti.IsRootPlaneDecomposition.lieAnnihilator_eq`,
  `TauCeti.IsRootPlaneDecomposition.finrank_quotient_lieAnnihilator`: the stabilizer and the
  dimension of the orbit.
* `TauCeti.IsRootPlaneDecomposition.lieAnnihilator_le_lieAnnihilator`: the stabilizer of `B p`
  lies in that of `B q` when every root vanishing at `p` vanishes at `q`.
* `TauCeti.IsRootPlaneDecomposition.mem_of_lie_eq_zero`: the centralizer of an element of `t` at
  which no root of a nonzero plane vanishes is `t`.
* `TauCeti.IsRootPlaneDecomposition.finrank_radical_liftHeightHessian`,
  `TauCeti.IsRootPlaneDecomposition.nondegenerate_liftHeightHessian_iff`: nullity and
  nondegeneracy of the Hessian on the tangent model.
* `TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv`: the KKS form in the root planes.
* `TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv_sign_smul_pos`: the KKS form is
  positive against the rotation `(sign(α_i(p)) J_i u_i)_i`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits and their height functions).
-/

public section

open Module (Dual finrank)
open QuadraticMap

/-! ### The descent to the tangent model -/

namespace LinearMap.BilinForm

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LinearMap.BilinForm R L}
  {p X : L}

/-- **The polar form of the height Hessian.** For an invariant form and commuting `p` and `X`, the
polar form of the quadratic form of the height Hessian is `(A, C) ↦ -2 B(⁅A, p⁆, ⁅C, X⁆)`. -/
theorem polar_toQuadraticMap_heightHessian (hB : B.lieInvariant L) (hXp : ⁅X, p⁆ = 0) (A C : L) :
    polar (B.heightHessian p X).toQuadraticMap A C = -(2 * B ⁅A, p⁆ ⁅C, X⁆) := by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, heightHessian_apply, heightHessian_apply,
    hB.apply_lie_lie_comm hXp C A]
  ring

/-- **The height Hessian descends to the tangent model.** For an invariant form and commuting `p`
and `X`, the stabilizer `L_ν` of `ν = B p` lies in the radical of the quadratic form of the height
Hessian, which is therefore induced by a quadratic form on the algebraic tangent model `L ⧸ L_ν`
of the coadjoint orbit through `ν` (`LinearMap.BilinForm.liftHeightHessian`). -/
theorem lieAnnihilator_le_radical_toQuadraticMap_heightHessian (hB : B.lieInvariant L)
    (hXp : ⁅X, p⁆ = 0) :
    (TauCeti.lieAnnihilator R L (B p)).toSubmodule ≤
      (B.heightHessian p X).toQuadraticMap.radical := by
  intro A hA
  rw [LieSubalgebra.mem_toSubmodule, hB.mem_lieAnnihilator_iff] at hA
  refine mem_radical_iff'.mpr ⟨by simp [hA], fun C ↦ ?_⟩
  have hAC : B ⁅C, p⁆ ⁅A, X⁆ = 0 := by rw [← hB.apply_lie_lie_comm hXp, hA, LinearMap.zero_apply]
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, heightHessian_apply, map_add,
    LinearMap.add_apply, hA, hAC, LinearMap.zero_apply]
  ring

/-- **The height Hessian on the tangent model.** For an invariant form and commuting `p` and `X`,
the quadratic form on the algebraic tangent model `L ⧸ L_ν` of the coadjoint orbit through
`ν = B p` induced by the height Hessian
(`LinearMap.BilinForm.lieAnnihilator_le_radical_toQuadraticMap_heightHessian`). -/
def liftHeightHessian (hB : B.lieInvariant L) (hXp : ⁅X, p⁆ = 0) :
    QuadraticForm R (L ⧸ (TauCeti.lieAnnihilator R L (B p)).toSubmodule) :=
  (B.heightHessian p X).toQuadraticMap.lift _
    (lieAnnihilator_le_radical_toQuadraticMap_heightHessian hB hXp)

@[simp]
theorem liftHeightHessian_mk (hB : B.lieInvariant L) (hXp : ⁅X, p⁆ = 0) (A : L) :
    liftHeightHessian hB hXp (Submodule.Quotient.mk A) = B.heightHessian p X A A :=
  lift_mk _ A

section LinearOrderedField

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L] {B : LinearMap.BilinForm K L} {p X : L}

/-- Descending the height Hessian to the tangent model `L ⧸ L_ν` preserves its positive index of
inertia. -/
@[simp]
theorem sigPos_liftHeightHessian (hB : B.lieInvariant L) (hXp : ⁅X, p⁆ = 0) :
    sigPos (liftHeightHessian hB hXp) = sigPos (B.heightHessian p X).toQuadraticMap :=
  QuadraticForm.sigPos_lift _ _ _

/-- Descending the height Hessian to the tangent model `L ⧸ L_ν` preserves its negative index of
inertia, the Morse index. -/
@[simp]
theorem sigNeg_liftHeightHessian (hB : B.lieInvariant L) (hXp : ⁅X, p⁆ = 0) :
    sigNeg (liftHeightHessian hB hXp) = sigNeg (B.heightHessian p X).toQuadraticMap :=
  QuadraticForm.sigNeg_lift _ _ _

end LinearOrderedField

end LinearMap.BilinForm

/-! ### The stabilizer and the dimension of the orbit -/

namespace TauCeti

open LinearMap.BilinForm

namespace IsRootPlaneDecomposition

section Domain

variable {R L ι : Type*} [CommRing R] [PartialOrder R] [LieRing L] [LieAlgebra R L]
  {B : LinearMap.BilinForm R L} {t : Submodule R L} {α : ι → Dual R t}
  {E : ι → Submodule R L} {J : (i : ι) → Module.End R (E i)}

/-- The planes indexed by the complement of `s` span `L` together with `t` and the planes indexed
by `s`. -/
private theorem codisjoint_biSup_compl [Fintype ι] [DecidableEq ι]
    (hD : IsRootPlaneDecomposition B t α E J) (s : Finset ι) :
    Codisjoint (t ⊔ ⨆ i ∈ s, E i) (⨆ i ∈ sᶜ, E i) := by
  have hsplit : ⨆ i, E i = (⨆ i ∈ s, E i) ⊔ ⨆ i ∈ sᶜ, E i := by
    rw [← Finset.iSup_union, Finset.union_compl]
    simp
  rw [codisjoint_iff, sup_assoc, ← hsplit, hD.sup_eq_top]

variable [NoZeroDivisors R]

/-- A sum of vectors in planes moved by `X` can commute with `X` only if it vanishes. -/
private theorem eq_zero_of_mem_biSup_of_lie_eq_zero
    (hD : IsRootPlaneDecomposition B t α E J) {s : Finset ι} {X : t}
    (hX : ∀ i ∈ s, E i ≠ ⊥ → α i X ≠ 0) {v : L} (hv : v ∈ ⨆ i ∈ s, E i)
    (h : ⁅v, (X : L)⁆ = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E v).mp hv
  rw [sum_lie] at h
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero E).mp hD.iSupIndep s
    (fun i ↦ ⁅(a i : L), (X : L)⁆) (fun i _ ↦ by
      rw [(hD.isRootPlane i).lie_left]
      exact neg_mem (Submodule.smul_mem _ _ (J i (a i)).property)) h
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases hE : E i = ⊥
  · exact (Submodule.mem_bot R).mp (hE.le (a i).property)
  have he := (hD.isRootPlane i).apply_lie_lie_self X (a i) (a i)
  rw [hzero i hi, map_zero] at he
  exact hD.eq_zero_of_apply_self_eq_zero (a i).property
    ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (hX i hi hE)))

/-- **The centralizer of a regular element.** Suppose no root of a nonzero plane vanishes
at `X ∈ t`. Then every element commuting with `X` lies in `t`. The bracket with `X` preserves
each plane, so independence of the planes forces each component to commute with `X` separately.
The form need not be invariant or separating. -/
theorem mem_of_lie_eq_zero (hD : IsRootPlaneDecomposition B t α E J)
    {X : t} (hX : ∀ i, E i ≠ ⊥ → α i X ≠ 0) {q : L} (h : ⁅(X : L), q⁆ = 0) : q ∈ t := by
  have hq : q ∈ t ⊔ ⨆ i, E i := hD.sup_eq_top.ge Submodule.mem_top
  obtain ⟨H, hH, v, hv, rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hv
  rw [lie_add, hD.lie_eq_zero X.property hH, zero_add, ← lie_skew, neg_eq_zero] at h
  rwa [hD.eq_zero_of_mem_biSup_of_lie_eq_zero (fun i _ ↦ hX i) hs h, add_zero]

/-- **Comparing stabilizers of torus covectors.** For an invariant form and `p, q ∈ t` such that
every root vanishing at `p` vanishes at `q`, the stabilizer of `B p` lies in that of `B q`. The form
need not be separating. -/
theorem lieAnnihilator_le_lieAnnihilator (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) {p q : t} (hpq : ∀ i, α i p = 0 → α i q = 0) :
    lieAnnihilator R L (B p) ≤ lieAnnihilator R L (B q) := by
  -- Write `x = H + Σ v_i` with `H ∈ t` and `v_i ∈ E_i`. Each `v_i` has `α_i(p) = 0` or `v_i = 0`,
  -- and in either case `⁅v_i, q⁆ = -(α_i(q) • J v_i) = 0`.
  intro x hx
  rw [hB.mem_lieAnnihilator_iff] at hx ⊢
  obtain ⟨H, hH, v, hv, rfl⟩ := Submodule.mem_sup.mp (hD.sup_eq_top.ge (Submodule.mem_top (x := x)))
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E v).mp hs
  -- The bracket with `r ∈ t` rotates each component within its plane.
  have hlie (r : t) :
      ⁅H + ∑ i ∈ s, (a i : L), (r : L)⁆ = -∑ i ∈ s, α i r • (J i (a i) : L) := by
    rw [add_lie, hD.lie_eq_zero hH r.property, zero_add, sum_lie, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hD.isRootPlane i).lie_left (a i) r
  have hzero (k : ι) (hk : k ∈ s) : α k q • (J k (a k) : L) = 0 := by
    -- Pairing `⁅x, p⁆` with `J v_k` leaves the term `α_k(p) B(v_k, v_k)`.
    have hk' : α k p * B (a k) (a k) = 0 := by
      have := congrArg (fun f ↦ -f (J k (a k) : L)) hx
      simp only [hlie, map_neg, LinearMap.neg_apply, neg_neg, LinearMap.zero_apply, neg_zero,
        map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
      rwa [Finset.sum_eq_single k (fun i _ hik ↦ by
        rw [hD.apply_eq_zero hik (J i (a i)).property (J k (a k)).property, mul_zero])
        (fun h ↦ absurd hk h), (hD.isRootPlane k).apply_map_map] at this
    rcases mul_eq_zero.mp hk' with hp | ha
    · rw [hpq k hp, zero_smul]
    · rw [Submodule.coe_eq_zero.mp (hD.eq_zero_of_apply_self_eq_zero (a k).property ha), map_zero,
        Submodule.coe_zero, smul_zero]
  rw [hlie, Finset.sum_eq_zero hzero, neg_zero, map_zero]

variable [Fintype ι]

/-- The planes `E_i` with `α_i(p) ≠ 0` meet the stabilizer of `ν = B p` only in `0`, for a
separating invariant form and `p ∈ t`. -/
theorem disjoint_biSup_lieAnnihilator [DecidableEq R] [DecidableEq ι]
    (hD : IsRootPlaneDecomposition B t α E J) (hB : B.lieInvariant L) (hsep : B.SeparatingLeft)
    (p : t) :
    Disjoint (⨆ i ∈ ({i | α i p = 0} : Finset ι)ᶜ, E i)
      (lieAnnihilator R L (B p)).toSubmodule := by
  refine Submodule.disjoint_def.mpr fun x hxA hxN ↦
    hD.eq_zero_of_mem_biSup_of_lie_eq_zero (X := p) (fun i hi _ ↦ by simpa using hi) hxA ?_
  rw [LieSubalgebra.mem_toSubmodule, hB.mem_lieAnnihilator_iff] at hxN
  exact hsep _ fun y ↦ by rw [hxN, LinearMap.zero_apply]

/-- **The stabilizer in a root-plane decomposition.** For a separating invariant form and
`p ∈ t`, the stabilizer of `ν = B p` is `t` together with the root planes whose roots vanish at
`p`. -/
theorem lieAnnihilator_eq [DecidableEq R] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    (lieAnnihilator R L (B p)).toSubmodule = t ⊔ ⨆ i ∈ ({i | α i p = 0} : Finset ι), E i := by
  classical
  set s : Finset ι := {i | α i p = 0}
  set N := (lieAnnihilator R L (B p)).toSubmodule
  have hle : t ⊔ ⨆ i ∈ s, E i ≤ N := by
    refine sup_le (fun H hH ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
    · rw [LieSubalgebra.mem_toSubmodule, hB.mem_lieAnnihilator_iff, hD.lie_eq_zero hH p.property,
        map_zero]
    · exact (hD.isRootPlane i).le_lieAnnihilator hB (by simpa [s] using hi)
  calc N = ((t ⊔ ⨆ i ∈ s, E i) ⊔ ⨆ i ∈ sᶜ, E i) ⊓ N := by
        rw [codisjoint_iff.mp (hD.codisjoint_biSup_compl s), top_inf_eq]
    _ = t ⊔ ⨆ i ∈ s, E i := by
        rw [sup_inf_assoc_of_le _ hle, (hD.disjoint_biSup_lieAnnihilator hB hsep p).eq_bot,
          sup_bot_eq]

/-- The planes `E_i` with `α_i(p) ≠ 0` are a complement of the stabilizer of `ν = B p`, for a
separating invariant form and `p ∈ t`. -/
private theorem isCompl_lieAnnihilator [DecidableEq R] [DecidableEq ι]
    (hD : IsRootPlaneDecomposition B t α E J) (hB : B.lieInvariant L) (hsep : B.SeparatingLeft)
    (p : t) : IsCompl (lieAnnihilator R L (B p)).toSubmodule
      (⨆ i ∈ ({i | α i p = 0} : Finset ι)ᶜ, E i) := by
  refine ⟨(hD.disjoint_biSup_lieAnnihilator hB hsep p).symm, ?_⟩
  rw [hD.lieAnnihilator_eq hB hsep p]
  exact hD.codisjoint_biSup_compl _

end Domain

section LinearOrderedField

variable {K L ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι]
  {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t} {E : ι → Submodule K L}
  {J : (i : ι) → Module.End K (E i)}

omit [IsStrictOrderedRing K] in
/-- **The dimension of the coadjoint orbit through a torus element.** For a separating invariant
form and `p ∈ t`, the algebraic tangent model `L ⧸ L_ν` of the orbit through `ν = B p` has
dimension `∑ {dim E_i | α_i(p) ≠ 0}`. -/
theorem finrank_quotient_lieAnnihilator (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    finrank K (L ⧸ (lieAnnihilator K L (B p)).toSubmodule) =
      ∑ i with α i p ≠ 0, finrank K (E i) := by
  classical
  rw [(Submodule.quotientEquivOfIsCompl _ _ (hD.isCompl_lieAnnihilator hB hsep p)).finrank_eq,
    finrank_biSup_eq_sum_finrank_of_iSupIndep hD.iSupIndep, Finset.compl_filter]

/-- **The nullity of a height on the tangent model.** For a separating invariant form and
`p, X ∈ t`, the radical of the height Hessian induced on the tangent model `L ⧸ L_ν` of the orbit
through `ν = B p` has dimension `∑ {dim E_i | α_i(p) ≠ 0, α_i(X) = 0}`. -/
theorem finrank_radical_liftHeightHessian (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p X : t) :
    finrank K (liftHeightHessian hB (hD.lie_eq_zero X.property p.property)).radical =
      ∑ i with α i p ≠ 0 ∧ α i X = 0, finrank K (E i) := by
  have hrad := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := liftHeightHessian hB (hD.lie_eq_zero X.property p.property))
  rw [sigPos_liftHeightHessian, sigNeg_liftHeightHessian, hD.sigPos_toQuadraticMap_heightHessian,
    hD.sigNeg_toQuadraticMap_heightHessian, hD.finrank_quotient_lieAnnihilator hB hsep] at hrad
  -- Each plane with `α_i(p) ≠ 0` is counted by exactly one of the three sums.
  have hsum : (∑ i with α i p * α i X < 0, finrank K (E i)) +
      (∑ i with 0 < α i p * α i X, finrank K (E i)) +
      ∑ i with α i p ≠ 0 ∧ α i X = 0, finrank K (E i) =
        ∑ i with α i p ≠ 0, finrank K (E i) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (α i p) 0 with hp | hp
    · simp [hp]
    rcases eq_or_ne (α i X) 0 with hX | hX
    · simp [hp, hX]
    rcases (mul_ne_zero hp hX).lt_or_gt with h | h
    · simp [hp, hX, h, h.not_gt]
    · simp [hp, hX, h, h.not_gt]
  omega

omit [Fintype ι] in
/-- **Nondegeneracy of a height on the tangent model.** For a separating invariant form, all of
whose root planes are nonzero, and `p, X ∈ t`, the height Hessian induced on the tangent model
`L ⧸ L_ν` of the orbit through `ν = B p` is nondegenerate exactly when `α_i(X) ≠ 0` for every root
plane with `α_i(p) ≠ 0`. In particular it is nondegenerate when no root vanishes at `X`. -/
theorem nondegenerate_liftHeightHessian_iff [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (hE : ∀ i, E i ≠ ⊥) (p X : t) :
    (liftHeightHessian hB (hD.lie_eq_zero X.property p.property)).Nondegenerate ↔
      ∀ i, α i p ≠ 0 → α i X ≠ 0 := by
  have := Fintype.ofFinite ι
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero,
    hD.finrank_radical_liftHeightHessian hB hsep, Finset.sum_eq_zero_iff]
  simp [Submodule.finrank_eq_zero, hE]

end LinearOrderedField

/-! ### The tangent model as a sum of root planes -/

section RootPlanes

variable {K L ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] [Fintype ι]
  {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t} {E : ι → Submodule K L}
  {J : (i : ι) → Module.End K (E i)}

open scoped Classical in
/-- The map `u ↦ [∑ u_i]` from the product of the planes `E_i` with `α_i(p) ≠ 0` to the tangent
model `L ⧸ L_ν`, `ν = B p`. -/
private noncomputable def toTangentModel (B : LinearMap.BilinForm K L) (α : ι → Dual K t)
    (E : ι → Submodule K L) (p : t) :
    ((i : {i // α i p ≠ 0}) → E i) →ₗ[K] L ⧸ (lieAnnihilator K L (B p)).toSubmodule :=
  (lieAnnihilator K L (B p)).toSubmodule.mkQ ∘ₗ
    LinearMap.lsum K (fun i : {i // α i p ≠ 0} ↦ E i) K fun i ↦ (E i).subtype

omit [IsStrictOrderedRing K] in
private theorem toTangentModel_apply (p : t) (u : (i : {i // α i p ≠ 0}) → E i) :
    toTangentModel B α E p u = Submodule.Quotient.mk (∑ i, (u i : L)) := by
  simp [toTangentModel, ← Submodule.mkQ_apply, map_sum]

omit [IsStrictOrderedRing K] in
private theorem toTangentModel_single [DecidableEq ι] (p : t) (i : {i // α i p ≠ 0}) (v : E i) :
    toTangentModel B α E p (Pi.single i v) = Submodule.Quotient.mk (v : L) := by
  rw [toTangentModel, LinearMap.comp_apply, Submodule.mkQ_apply]
  -- `toTangentModel` builds `LinearMap.lsum` with the classical `DecidableEq`, but the linear map
  -- `LinearMap.lsum` gives does not depend on that instance.
  exact congrArg Submodule.Quotient.mk
    (LinearMap.lsum_piSingle K (fun i : {i // α i p ≠ 0} ↦ E i) K (fun i ↦ (E i).subtype) i v)

omit [IsStrictOrderedRing K] in
/-- The KKS form in the planes: `ω_ν([∑ u_i], [∑ v_i]) = ∑ α_i(p) B(J_i u_i, v_i)`. Distinct planes
are orthogonal, and on one plane the Kirillov form is `α_i(p) B(J_i ·, ·)`
(`TauCeti.IsRootPlane.apply_lie`). -/
private theorem kksForm_toTangentModel (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) (u v : (i : {i // α i p ≠ 0}) → E i) :
    Module.Dual.kksForm (B p) (toTangentModel B α E p u) (toTangentModel B α E p v) =
      ∑ i : {i // α i p ≠ 0}, α i p * B (J i (u i)) (v i) := by
  rw [toTangentModel_apply, toTangentModel_apply, Module.Dual.kksForm_mk]
  exact hD.apply_lie_sum_sum hB Subtype.val_injective p u v

/-- The taming quantity in the planes: against the rotation `(sign(α_i(p)) J_i u_i)_i`, the KKS
form is `∑ |α_i(p)| B(u_i, u_i)`. -/
private theorem kksForm_toTangentModel_sign_smul (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) (u : (i : {i // α i p ≠ 0}) → E i) :
    Module.Dual.kksForm (B p) (toTangentModel B α E p u)
        (toTangentModel B α E p fun i ↦ (SignType.sign (α i p) : K) • J i (u i)) =
      ∑ i : {i // α i p ≠ 0}, |α i p| * B (u i) (u i) := by
  rw [hD.kksForm_toTangentModel hB]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, map_smul, smul_eq_mul, (hD.isRootPlane i).apply_map_map, ← mul_assoc,
    self_mul_sign]

/-- The taming quantity `∑ |α_i(p)| B(u_i, u_i)` is positive for `u ≠ 0`. -/
private theorem sum_abs_mul_apply_pos (hD : IsRootPlaneDecomposition B t α E J) (p : t)
    {u : (i : {i // α i p ≠ 0}) → E i} (hu : u ≠ 0) :
    0 < ∑ i : {i // α i p ≠ 0}, |α i p| * B (u i) (u i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (abs_nonneg _) (hD.apply_self_nonneg (u j).property))
    ⟨i, Finset.mem_univ _, mul_pos (abs_pos.mpr i.property) (hD.pos _ (u i).property ?_)⟩
  exact fun h ↦ hi (Subtype.ext h)

private theorem injective_toTangentModel (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) : Function.Injective (toTangentModel B α E p) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ by_contra fun hu0 ↦ ?_
  have h := hD.kksForm_toTangentModel_sign_smul hB p u
  rw [hu, map_zero, LinearMap.zero_apply] at h
  exact (hD.sum_abs_mul_apply_pos p hu0).ne h

variable [FiniteDimensional K L]

omit [Fintype ι] [IsStrictOrderedRing K] in
private theorem finrank_pi_eq_finrank_quotient [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    finrank K ((i : {i // α i p ≠ 0}) → E i) =
      finrank K (L ⧸ (lieAnnihilator K L (B p)).toSubmodule) := by
  classical
  have := Fintype.ofFinite ι
  rw [Module.finrank_pi_fintype, hD.finrank_quotient_lieAnnihilator hB hsep p]
  exact (Finset.sum_subtype _ (fun i ↦ by simp) (fun i ↦ finrank K (E i))).symm

/-- **The tangent model of the orbit through a torus point.** For a separating invariant form and
`p ∈ t`, the map `u ↦ [∑ u_i]` is a linear isomorphism from the product of the planes `E_i` with
`α_i(p) ≠ 0` onto the algebraic tangent model `L ⧸ L_ν` of the coadjoint orbit through `ν = B p`
(`TauCeti.IsRootPlaneDecomposition.tangentModelEquiv_apply`). -/
noncomputable def tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    ((i : {i // α i p ≠ 0}) → E i) ≃ₗ[K] L ⧸ (lieAnnihilator K L (B p)).toSubmodule :=
  (toTangentModel B α E p).linearEquivOfInjective (hD.injective_toTangentModel hB p)
    (hD.finrank_pi_eq_finrank_quotient hB hsep p)

@[simp]
theorem tangentModelEquiv_apply (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u : (i : {i // α i p ≠ 0}) → E i) :
    hD.tangentModelEquiv hB hsep p u = Submodule.Quotient.mk (∑ i, (u i : L)) :=
  toTangentModel_apply p u

/-- A vector `v` of a plane `E_i` with `α_i(p) ≠ 0` is the image of the family that is `v` at `i`
and zero elsewhere. -/
theorem tangentModelEquiv_single [DecidableEq ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) (i : {i // α i p ≠ 0})
    (v : E i) :
    hD.tangentModelEquiv hB hsep p (Pi.single i v) = Submodule.Quotient.mk (v : L) :=
  toTangentModel_single p i v

/-- **The KKS form in the root planes.** For a separating invariant form and `p ∈ t`, the KKS form
of `ν = B p`, read through the identification of the tangent model with the planes moved by `p`,
is `ω_ν(u, v) = ∑ α_i(p) B(J_i u_i, v_i)`. -/
theorem kksForm_tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u v : (i : {i // α i p ≠ 0}) → E i) :
    Module.Dual.kksForm (B p) (hD.tangentModelEquiv hB hsep p u)
        (hD.tangentModelEquiv hB hsep p v) =
      ∑ i : {i // α i p ≠ 0}, α i p * B (J i (u i)) (v i) :=
  hD.kksForm_toTangentModel hB p u v

/-- **The KKS form against the chamber rotation.** For a separating invariant form and `p ∈ t`,
rotating each plane `E_i` with `α_i(p) ≠ 0` by `sign(α_i(p)) J_i` turns the KKS form of `ν = B p`
into `ω_ν(u, (sign(α_i(p)) J_i u_i)_i) = ∑ |α_i(p)| B(u_i, u_i)`. -/
theorem kksForm_tangentModelEquiv_sign_smul (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u : (i : {i // α i p ≠ 0}) → E i) :
    Module.Dual.kksForm (B p) (hD.tangentModelEquiv hB hsep p u)
        (hD.tangentModelEquiv hB hsep p fun i ↦ (SignType.sign (α i p) : K) • J i (u i)) =
      ∑ i : {i // α i p ≠ 0}, |α i p| * B (u i) (u i) :=
  hD.kksForm_toTangentModel_sign_smul hB p u

/-- **The KKS form is positive against the chamber rotation.** For a separating invariant form,
`p ∈ t` and `u ≠ 0`, `ω_ν(u, (sign(α_i(p)) J_i u_i)_i) > 0`, `ν = B p`. -/
theorem kksForm_tangentModelEquiv_sign_smul_pos (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    {u : (i : {i // α i p ≠ 0}) → E i} (hu : u ≠ 0) :
    0 < Module.Dual.kksForm (B p) (hD.tangentModelEquiv hB hsep p u)
      (hD.tangentModelEquiv hB hsep p fun i ↦ (SignType.sign (α i p) : K) • J i (u i)) :=
  hD.kksForm_tangentModelEquiv_sign_smul hB hsep p u ▸ hD.sum_abs_mul_apply_pos p hu

end RootPlanes

end IsRootPlaneDecomposition

end TauCeti
