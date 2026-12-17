/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.GenEigenspaceProjection
public import TauCeti.LinearAlgebra.End.Profinite.OrdinaryProjection
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.CompositionRange

/-!
# Projections onto topological generalized eigenspaces of profinite modules

Let `T` be an endomorphism of a module `M` over a commutative ring `R`, and let `(J i)` be a
finite quotient system for `(M, T)` (`Module.End.FiniteQuotientSystem`), so that `M` is the
inverse limit of the finite modules `M ⧸ J i`; for instance `M` is a finite module over a complete
noetherian local ring with finite residue field, with its adic filtration. For `c : R` the members
of the system are stable under `T - c`, so `T - c` has an ordinary projector `e_{T - c}`, the limit
of the factorial powers `(T - c) ^ n !`. The complementary idempotent, the non-ordinary
projection of `T - c`,

`Module.End.FiniteQuotientSystem.nonOrdinaryProjection h c = 1 - e_{T - c}`

reduces modulo every `J i` to the projection of the finite module `M ⧸ J i` onto the maximal
generalized `c`-eigenspace of the endomorphism induced by `T`
(`Module.End.maxGenEigenspaceProjection`). Its range consists of the vectors on which `T - c` is
topologically nilpotent, and `T - c` is bijective on its kernel. The range is in general not a
generalized eigenspace of `T` in the algebraic sense: for `T = c + p` on `ℤ_[p]` the projection is
the identity although no power of `T - c` kills a nonzero vector. This is why it is named after the
non-ordinary part of `T - c` rather than after `Module.End.maxGenEigenspace`.

For a second endomorphism `Q` commuting with `T` and preserving every `J i`, and `d : R`, the
product of the projections for `(T, c)` and `(Q, d)` is an idempotent whose range consists of the
vectors on which both `T - c` and `Q - d` are topologically nilpotent. Equivalently, its range is
the inverse limit of the intersections of the maximal generalized eigenspaces of the endomorphisms
of the finite quotients `M ⧸ J i`, and its image in each `M ⧸ J i` is that intersection.

These are the root selectors of ordinary Hecke theory over the ring of integers `O` of a `p`-adic
field: for the Hecke operators `T = T_{p,1}` and `Q = Q_{p,2}` acting on a finite `O`-module of
Siegel modular forms, the product of the projections for `c = α + β` and `d = αβ` cuts out the
summand with ordinary residual roots `α, β` at `p`.

## Main definitions

* `Module.End.FiniteQuotientSystem.nonOrdinaryProjection h c`: the idempotent `1 - e_{T - c}`.

## Main results

* `Module.End.FiniteQuotientSystem.mk_nonOrdinaryProjection`,
  `Module.End.FiniteQuotientSystem.eq_nonOrdinaryProjection_iff`: it is the unique
  endomorphism reducing modulo each `J i` to the finite projection onto the maximal generalized
  `c`-eigenspace.
* `Module.End.FiniteQuotientSystem.isIdempotentElem_nonOrdinaryProjection`,
  `Module.End.FiniteQuotientSystem.mem_range_nonOrdinaryProjection_iff`,
  `Module.End.FiniteQuotientSystem.mem_ker_nonOrdinaryProjection_iff`,
  `Module.End.FiniteQuotientSystem.bijOn_ker_nonOrdinaryProjection`: it is an idempotent,
  `T - c` is topologically nilpotent exactly on its range and bijective on its kernel, and a
  vector lies in its kernel exactly when each residue lies in the kernel of the finite projection.
* `Module.End.FiniteQuotientSystem.continuous_nonOrdinaryProjection`,
  `Module.End.FiniteQuotientSystem.isClosed_range_nonOrdinaryProjection`,
  `Module.End.FiniteQuotientSystem.isClosed_ker_nonOrdinaryProjection`: it is continuous for the
  inverse-limit topology, with closed range and kernel.
* `Module.End.FiniteQuotientSystem.map_mkQ_range_nonOrdinaryProjection`: the image of its
  range in `M ⧸ J i` is the maximal generalized `c`-eigenspace there.
* `Module.End.FiniteQuotientSystem.commute_nonOrdinaryProjection_of_commute`: it commutes
  with every endomorphism commuting with `T` and continuous for the system.
* `Module.End.FiniteQuotientSystem.nonOrdinaryProjection_eq_of_finite`,
  `Module.End.FiniteQuotientSystem.nonOrdinaryProjection_eq_of_forall_exists_le`: it is the
  finite projection when `M` is finite, and it does not depend on the system, among systems one of
  which is finer than the other.
* `Module.End.FiniteQuotientSystem.isIdempotentElem_nonOrdinaryProjection_mul`,
  `Module.End.FiniteQuotientSystem.mem_range_nonOrdinaryProjection_mul_iff`,
  `Module.End.FiniteQuotientSystem.map_mkQ_range_nonOrdinaryProjection_mul`,
  `Module.End.FiniteQuotientSystem.ker_nonOrdinaryProjection_mul`: the joint projection of
  two commuting endomorphisms is an idempotent selecting the vectors on which both root
  differences are topologically nilpotent, with image in each finite quotient the intersection of
  the two maximal generalized eigenspaces there.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §6.3 and §6.4 (the ordinary root idempotents).
* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. École Norm. Sup.
  (4) 19 (1986), §1.
-/

public section

open Function LinearMap Topology

namespace Module.End.FiniteQuotientSystem

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {T : Module.End R M} {ι : Type*} (h : T.FiniteQuotientSystem ι) (c : R)

/-- The non-ordinary projection `1 - e_{T - c}` of a module with a finite quotient system for `T`
onto the vectors on which `T - c` is topologically nilpotent, along the summand on which `T - c` is
invertible; here `e_{T - c} = lim (T - c) ^ n !` is the ordinary projector of `T - c`. Modulo each
member `J i` of the system it is the projection of `M ⧸ J i` onto the maximal generalized
`c`-eigenspace of the endomorphism induced by `T`. -/
noncomputable def nonOrdinaryProjection : Module.End R M :=
  1 - (h.ofLeComap _ (h.le_comap_sub_algebraMap c)).ordinaryProjection

theorem nonOrdinaryProjection_def :
    h.nonOrdinaryProjection c =
      1 - (h.ofLeComap _ (h.le_comap_sub_algebraMap c)).ordinaryProjection := by
  rw [nonOrdinaryProjection]

/-- The reduction of the projection modulo `J i` is the projection of `M ⧸ J i` onto the maximal
generalized `c`-eigenspace of the endomorphism induced by `T`. -/
@[simp]
theorem mk_nonOrdinaryProjection (i : ι) (x : M) :
    (Submodule.Quotient.mk (h.nonOrdinaryProjection c x) : M ⧸ h.submodule i) =
      (h.mapQ i).maxGenEigenspaceProjection c (Submodule.Quotient.mk x) := by
  have he := (h.ofLeComap _ (h.le_comap_sub_algebraMap c)).mk_ordinaryProjection i x
  rw [mapQ_ofLeComap_sub_algebraMap] at he
  rw [nonOrdinaryProjection_def, LinearMap.sub_apply, one_apply_eq_self,
    Submodule.Quotient.mk_sub, Module.End.maxGenEigenspaceProjection_def, LinearMap.sub_apply,
    one_apply_eq_self]
  exact congrArg (Submodule.Quotient.mk x - ·) he

/-- The projection intertwines the quotient map `M → M ⧸ J i` with the finite projection onto the
maximal generalized `c`-eigenspace of the endomorphism of `M ⧸ J i` induced by `T`. -/
theorem mkQ_comp_nonOrdinaryProjection (i : ι) :
    (h.submodule i).mkQ ∘ₗ h.nonOrdinaryProjection c =
      (h.mapQ i).maxGenEigenspaceProjection c ∘ₗ (h.submodule i).mkQ :=
  LinearMap.ext (h.mk_nonOrdinaryProjection c i)

/-- The projection is the only endomorphism of `M` reducing modulo every `J i` to the projection
onto the maximal generalized `c`-eigenspace of the endomorphism of `M ⧸ J i` induced by `T`. -/
theorem eq_nonOrdinaryProjection_iff {e : Module.End R M} :
    e = h.nonOrdinaryProjection c ↔ ∀ i x, (Submodule.Quotient.mk (e x) : M ⧸ h.submodule i) =
      (h.mapQ i).maxGenEigenspaceProjection c (Submodule.Quotient.mk x) := by
  refine ⟨fun he i x ↦ he ▸ h.mk_nonOrdinaryProjection c i x, fun he ↦ LinearMap.ext fun x ↦
    h.eq_iff_forall_sModEq.2 fun i ↦ ?_⟩
  rw [SModEq.def, he, mk_nonOrdinaryProjection]

/-- The projection `1 - e_{T - c}` is idempotent. -/
theorem isIdempotentElem_nonOrdinaryProjection :
    IsIdempotentElem (h.nonOrdinaryProjection c) :=
  (isIdempotentElem_ordinaryProjection _).one_sub

/-- The projection fixes its own values. -/
@[simp]
theorem nonOrdinaryProjection_nonOrdinaryProjection_apply (x : M) :
    h.nonOrdinaryProjection c (h.nonOrdinaryProjection c x) = h.nonOrdinaryProjection c x :=
  congrArg (· x) (h.isIdempotentElem_nonOrdinaryProjection c).eq

/-- A vector lies in the range of the projection exactly when `T - c` is topologically nilpotent
on it: for every `i`, some power of `T - c` maps it into `J i`. -/
theorem mem_range_nonOrdinaryProjection_iff {x : M} :
    x ∈ range (h.nonOrdinaryProjection c) ↔
      ∀ i, ∃ k, ((T - algebraMap R (Module.End R M) c) ^ k) x ∈ h.submodule i := by
  rw [nonOrdinaryProjection_def,
    ← (isIdempotentElem_ordinaryProjection _).ker_eq_range_one_sub, mem_ker_ordinaryProjection_iff,
    ofLeComap_submodule]

/-- A vector lies in the range of the projection exactly when each of its residues lies in the
maximal generalized `c`-eigenspace of the endomorphism of the finite quotient `M ⧸ J i` induced by
`T`. -/
theorem mem_range_nonOrdinaryProjection_iff_forall_mk_mem {x : M} :
    x ∈ range (h.nonOrdinaryProjection c) ↔
      ∀ i, (Submodule.Quotient.mk x : M ⧸ h.submodule i) ∈ (h.mapQ i).maxGenEigenspace c := by
  simp_rw [← Module.End.range_maxGenEigenspaceProjection,
    (h.isIdempotentElem_nonOrdinaryProjection c).mem_range_iff,
    Module.End.isIdempotentElem_maxGenEigenspaceProjection.mem_range_iff, h.eq_iff_forall_sModEq,
    SModEq.def, mk_nonOrdinaryProjection]

/-- The projection fixes every vector on which `T - c` is topologically nilpotent. -/
theorem nonOrdinaryProjection_apply_of_forall_exists {x : M}
    (hx : ∀ i, ∃ k, ((T - algebraMap R (Module.End R M) c) ^ k) x ∈ h.submodule i) :
    h.nonOrdinaryProjection c x = x :=
  (h.isIdempotentElem_nonOrdinaryProjection c).mem_range_iff.1
    ((h.mem_range_nonOrdinaryProjection_iff c).2 hx)

/-- The image of the range of the projection in the finite quotient `M ⧸ J i` is the maximal
generalized `c`-eigenspace of the endomorphism induced by `T`. -/
theorem map_mkQ_range_nonOrdinaryProjection (i : ι) :
    (range (h.nonOrdinaryProjection c)).map (h.submodule i).mkQ =
      (h.mapQ i).maxGenEigenspace c := by
  rw [← range_comp, mkQ_comp_nonOrdinaryProjection, range_comp_of_range_eq_top _
    (Submodule.range_mkQ _), Module.End.range_maxGenEigenspaceProjection]

/-- The kernel of the projection is the ordinary part of `T - c`, on which `T - c` is
invertible. -/
theorem ker_nonOrdinaryProjection :
    ker (h.nonOrdinaryProjection c) =
      range (h.ofLeComap _ (h.le_comap_sub_algebraMap c)).ordinaryProjection := by
  rw [nonOrdinaryProjection_def,
    ← (isIdempotentElem_ordinaryProjection _).range_eq_ker_one_sub]

/-- A vector lies in the kernel of the projection exactly when each of its residues lies in the
kernel of the projection of the finite quotient `M ⧸ J i` onto the maximal generalized
`c`-eigenspace of the endomorphism induced by `T`. -/
theorem mem_ker_nonOrdinaryProjection_iff {x : M} :
    x ∈ ker (h.nonOrdinaryProjection c) ↔
      ∀ i, (Submodule.Quotient.mk x : M ⧸ h.submodule i) ∈
        ker ((h.mapQ i).maxGenEigenspaceProjection c) := by
  simp_rw [mem_ker, h.eq_iff_forall_sModEq (y := 0), SModEq.def, mk_nonOrdinaryProjection,
    Submodule.Quotient.mk_zero]

/-- `T - c` restricts to a bijection of the kernel of the projection. -/
theorem bijOn_ker_nonOrdinaryProjection :
    Set.BijOn (T - algebraMap R (Module.End R M) c) (ker (h.nonOrdinaryProjection c))
      (ker (h.nonOrdinaryProjection c)) := by
  rw [ker_nonOrdinaryProjection]
  exact bijOn_range_ordinaryProjection _

/-- The projection preserves every member of the system. -/
theorem le_comap_nonOrdinaryProjection (i : ι) :
    h.submodule i ≤ (h.submodule i).comap (h.nonOrdinaryProjection c) := fun x hx ↦ by
  rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero, mk_nonOrdinaryProjection,
    (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]

/-- The projection is continuous for the inverse-limit topology. -/
theorem continuous_nonOrdinaryProjection :
    Continuous[h.topology, h.topology] (h.nonOrdinaryProjection c) :=
  h.continuous_of_forall_exists_le_comap h _ fun i ↦ ⟨i, h.le_comap_nonOrdinaryProjection c i⟩

/-- The range of the projection is closed in the inverse-limit topology. -/
theorem isClosed_range_nonOrdinaryProjection :
    IsClosed[h.topology] (range (h.nonOrdinaryProjection c) : Set M) := by
  let _ := h.topology
  have _ := h.t2Space
  have hset : (range (h.nonOrdinaryProjection c) : Set M) =
      {x | h.nonOrdinaryProjection c x = x} :=
    Set.ext fun _ ↦ (h.isIdempotentElem_nonOrdinaryProjection c).mem_range_iff
  rw [hset]
  exact isClosed_eq (h.continuous_nonOrdinaryProjection c) continuous_id

/-- The kernel of the projection is closed in the inverse-limit topology. -/
theorem isClosed_ker_nonOrdinaryProjection :
    IsClosed[h.topology] (ker (h.nonOrdinaryProjection c) : Set M) := by
  let _ := h.topology
  have _ := h.t2Space
  exact isClosed_singleton.preimage (h.continuous_nonOrdinaryProjection c)

section Naturality

variable {T' : Module.End R N} {κ : Type*} (h' : T'.FiniteQuotientSystem κ)

/-- Naturality of the projection: a linear map intertwining `T` and `T'` that is continuous for the
two systems intertwines the non-ordinary projections `1 - e_{T - c}` and `1 - e_{T' - c}`, the
projections onto the vectors on which `T - c`, resp. `T' - c`, is topologically nilpotent. -/
theorem nonOrdinaryProjection_comp_eq_comp_nonOrdinaryProjection {f : M →ₗ[R] N}
    (hf : T' ∘ₗ f = f ∘ₗ T) (hf' : ∀ k, ∃ i, h.submodule i ≤ (h'.submodule k).comap f) :
    h'.nonOrdinaryProjection c ∘ₗ f = f ∘ₗ h.nonOrdinaryProjection c := by
  rw [nonOrdinaryProjection_def, nonOrdinaryProjection_def, sub_comp, comp_sub,
    ordinaryProjection_comp_eq_comp_ordinaryProjection (h.ofLeComap _ (h.le_comap_sub_algebraMap c))
      (h'.ofLeComap _ (h'.le_comap_sub_algebraMap c))
      (Module.End.sub_algebraMap_comp_eq_comp_sub_algebraMap hf c) hf', Module.End.one_eq_id,
    Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]

/-- The projection does not depend on the finite quotient system, among systems one of which is
finer than the other. -/
theorem nonOrdinaryProjection_eq_of_forall_exists_le (h' : T.FiniteQuotientSystem κ)
    (hle : ∀ k, ∃ i, h.submodule i ≤ h'.submodule k) :
    h'.nonOrdinaryProjection c = h.nonOrdinaryProjection c := by
  simpa using h.nonOrdinaryProjection_comp_eq_comp_nonOrdinaryProjection c h'
    (f := LinearMap.id) rfl fun k ↦ by simpa only [Submodule.comap_id] using hle k

end Naturality

/-- The projection commutes with every endomorphism commuting with `T` that is continuous for the
system, in that the preimage of every `J i` contains some `J j`. -/
theorem commute_nonOrdinaryProjection_of_commute {S : Module.End R M} (hST : Commute S T)
    (hS : ∀ i, ∃ j, h.submodule j ≤ (h.submodule i).comap S) :
    Commute S (h.nonOrdinaryProjection c) :=
  (h.nonOrdinaryProjection_comp_eq_comp_nonOrdinaryProjection c h hST.symm.eq hS).symm

/-- The projection commutes with `T`. -/
theorem commute_nonOrdinaryProjection : Commute T (h.nonOrdinaryProjection c) :=
  h.commute_nonOrdinaryProjection_of_commute c (Commute.refl T) fun i ↦ ⟨i, h.le_comap i⟩

/-- On a module that is finite as a set, the projection of any finite quotient system is the
projection onto the maximal generalized `c`-eigenspace of `T` as an endomorphism of a finite
module. -/
theorem nonOrdinaryProjection_eq_of_finite [Finite M] :
    h.nonOrdinaryProjection c = T.maxGenEigenspaceProjection c := by
  rw [nonOrdinaryProjection_def, ordinaryProjection_eq_of_finite,
    Module.End.maxGenEigenspaceProjection_def]

/-- The projection is the identity exactly when `T - c` is topologically nilpotent: for every `x`
and every `i`, some power of `T - c` maps `x` into `J i`. -/
theorem nonOrdinaryProjection_eq_one_iff :
    h.nonOrdinaryProjection c = 1 ↔
      ∀ x i, ∃ k, ((T - algebraMap R (Module.End R M) c) ^ k) x ∈ h.submodule i := by
  rw [nonOrdinaryProjection_def, sub_eq_self, ordinaryProjection_eq_zero_iff,
    ofLeComap_submodule]

/-- The projection vanishes exactly when `T - c` is invertible. -/
theorem nonOrdinaryProjection_eq_zero_iff :
    h.nonOrdinaryProjection c = 0 ↔ IsUnit (T - algebraMap R (Module.End R M) c) := by
  rw [nonOrdinaryProjection_def, sub_eq_zero, eq_comm, ordinaryProjection_eq_one_iff]

/-! ### Joint projections of two commuting endomorphisms -/

variable {Q : Module.End R M} (hQ : ∀ i, h.submodule i ≤ (h.submodule i).comap Q) (d : R)

/-- The projections for `T` and for a commuting endomorphism `Q` preserving every `J i`
commute. -/
theorem commute_nonOrdinaryProjection_ofLeComap (hTQ : Commute T Q) :
    Commute (h.nonOrdinaryProjection c) ((h.ofLeComap Q hQ).nonOrdinaryProjection d) :=
  (h.commute_nonOrdinaryProjection_of_commute c
    ((h.ofLeComap Q hQ).commute_nonOrdinaryProjection_of_commute d hTQ
      fun i ↦ ⟨i, h.le_comap i⟩).symm fun i ↦
        ⟨i, (h.ofLeComap Q hQ).le_comap_nonOrdinaryProjection d i⟩).symm

/-- The product of the projections for two commuting endomorphisms is idempotent. -/
theorem isIdempotentElem_nonOrdinaryProjection_mul (hTQ : Commute T Q) :
    IsIdempotentElem
      (h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) :=
  IsIdempotentElem.mul_of_commute (h.commute_nonOrdinaryProjection_ofLeComap c hQ d hTQ)
    (h.isIdempotentElem_nonOrdinaryProjection c)
    ((h.ofLeComap Q hQ).isIdempotentElem_nonOrdinaryProjection d)

/-- The reduction of the joint projection modulo `J i` is the joint projection of the
endomorphisms of `M ⧸ J i` induced by `T` and `Q`. -/
theorem mk_nonOrdinaryProjection_mul (i : ι) (x : M) :
    (Submodule.Quotient.mk
        ((h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) x) :
          M ⧸ h.submodule i) =
      ((h.mapQ i).maxGenEigenspaceProjection c *
        Module.End.maxGenEigenspaceProjection ((h.submodule i).mapQ (h.submodule i) Q (hQ i)) d)
          (Submodule.Quotient.mk x) := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mk_nonOrdinaryProjection]
  have hQx := (h.ofLeComap Q hQ).mk_nonOrdinaryProjection d i x
  rw [ofLeComap_mapQ] at hQx
  exact congrArg _ hQx

/-- The joint projection intertwines the quotient map `M → M ⧸ J i` with the joint projection of
the endomorphisms of `M ⧸ J i` induced by `T` and `Q`. -/
theorem mkQ_comp_nonOrdinaryProjection_mul (i : ι) :
    (h.submodule i).mkQ ∘ₗ
        (h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) =
      ((h.mapQ i).maxGenEigenspaceProjection c *
        Module.End.maxGenEigenspaceProjection ((h.submodule i).mapQ (h.submodule i) Q (hQ i)) d) ∘ₗ
          (h.submodule i).mkQ :=
  LinearMap.ext (h.mk_nonOrdinaryProjection_mul c hQ d i)

/-- The range of the joint projection is the intersection of the ranges of the two projections. -/
theorem range_nonOrdinaryProjection_mul (hTQ : Commute T Q) :
    range (h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) =
      range (h.nonOrdinaryProjection c) ⊓
        range ((h.ofLeComap Q hQ).nonOrdinaryProjection d) :=
  range_mul_eq_inf_of_isCompl_ker_range _
    (h.commute_nonOrdinaryProjection_ofLeComap c hQ d hTQ)
    (h.isIdempotentElem_nonOrdinaryProjection c).isCompl.symm

/-- A vector lies in the range of the joint projection exactly when both `T - c` and `Q - d` are
topologically nilpotent on it, with possibly different exponents. -/
theorem mem_range_nonOrdinaryProjection_mul_iff (hTQ : Commute T Q) {x : M} :
    x ∈ range (h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) ↔
      (∀ i, ∃ k, ((T - algebraMap R (Module.End R M) c) ^ k) x ∈ h.submodule i) ∧
        ∀ i, ∃ k, ((Q - algebraMap R (Module.End R M) d) ^ k) x ∈ h.submodule i := by
  rw [h.range_nonOrdinaryProjection_mul c hQ d hTQ, Submodule.mem_inf,
    mem_range_nonOrdinaryProjection_iff, mem_range_nonOrdinaryProjection_iff,
    ofLeComap_submodule]

/-- The range of the joint projection is the inverse limit of the intersections of the maximal
generalized eigenspaces of the endomorphisms of the finite quotients `M ⧸ J i` induced by `T`
and `Q`. -/
theorem mem_range_nonOrdinaryProjection_mul_iff_forall_mk_mem (hTQ : Commute T Q) {x : M} :
    x ∈ range (h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) ↔
      ∀ i, (Submodule.Quotient.mk x : M ⧸ h.submodule i) ∈ (h.mapQ i).maxGenEigenspace c ⊓
        Module.End.maxGenEigenspace ((h.submodule i).mapQ (h.submodule i) Q (hQ i)) d := by
  rw [(h.isIdempotentElem_nonOrdinaryProjection_mul c hQ d hTQ).mem_range_iff,
    h.eq_iff_forall_sModEq]
  refine forall_congr' fun i ↦ ?_
  rw [SModEq.def, mk_nonOrdinaryProjection_mul,
    ← Module.End.range_maxGenEigenspaceProjection_mul (h.commute_mapQ_of_commute hQ hTQ i),
    (Module.End.isIdempotentElem_maxGenEigenspaceProjection_mul
      (h.commute_mapQ_of_commute hQ hTQ i) c d).mem_range_iff]

/-- The image of the range of the joint projection in the finite quotient `M ⧸ J i` is the
intersection of the maximal generalized eigenspaces of the endomorphisms induced by `T` and
`Q`. -/
theorem map_mkQ_range_nonOrdinaryProjection_mul (hTQ : Commute T Q) (i : ι) :
    (range (h.nonOrdinaryProjection c *
        (h.ofLeComap Q hQ).nonOrdinaryProjection d)).map (h.submodule i).mkQ =
      (h.mapQ i).maxGenEigenspace c ⊓
        Module.End.maxGenEigenspace ((h.submodule i).mapQ (h.submodule i) Q (hQ i)) d := by
  rw [← range_comp, mkQ_comp_nonOrdinaryProjection_mul,
    range_comp_of_range_eq_top _ (Submodule.range_mkQ _),
    Module.End.range_maxGenEigenspaceProjection_mul (h.commute_mapQ_of_commute hQ hTQ i)]

/-- The kernel of the joint projection is the sum of the kernel of the projection for `T`, on
which `T - c` is invertible, and the vectors of the range of that projection in the kernel of the
projection for `Q`, on which `Q - d` is invertible. Neither `T - c` nor `Q - d` need be invertible
on the whole kernel. -/
theorem ker_nonOrdinaryProjection_mul (hTQ : Commute T Q) :
    ker (h.nonOrdinaryProjection c * (h.ofLeComap Q hQ).nonOrdinaryProjection d) =
      ker (h.nonOrdinaryProjection c) ⊔ (range (h.nonOrdinaryProjection c) ⊓
        ker ((h.ofLeComap Q hQ).nonOrdinaryProjection d)) :=
  ker_mul_eq_sup_inf_of_isIdempotentElem
    (h.commute_nonOrdinaryProjection_ofLeComap c hQ d hTQ)
    (h.isIdempotentElem_nonOrdinaryProjection c)

end Module.End.FiniteQuotientSystem
