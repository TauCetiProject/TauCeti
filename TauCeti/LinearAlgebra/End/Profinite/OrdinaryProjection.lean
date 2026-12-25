/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrdinaryProjection.Basic
public import TauCeti.LinearAlgebra.End.QuotientSystem
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Hida's ordinary projector on a profinite module

Let `U` be an endomorphism of an `R`-module `M` and let `(J i)` be a finite quotient system for
`(M, U)` (`Module.End.FiniteQuotientSystem`), so that `M` is the inverse limit of the finite
modules `M ⧸ J i`. On each `M ⧸ J i` the induced endomorphism `U i` has the ordinary projector
`e_{U i} = U i ^ n !` of a finite module (`Module.End.ordinaryProjection`), for all large `n`.
These projectors are compatible along the system, so they glue to the **ordinary projector**
`e = lim_n U ^ n !` of `M` (`Module.End.FiniteQuotientSystem.ordinaryProjection`). No single
power of `U` equals `e` in general: for `U = p` on `ℤ_[p]` the projector is `0` although no
power of `p` vanishes.

## Main definitions

* `Module.End.FiniteQuotientSystem.ordinaryProjection`: the endomorphism `e` of `M` reducing
  modulo each `J i` to the ordinary projector of the endomorphism of `M ⧸ J i` induced by `U`.

## Main results

* `Module.End.FiniteQuotientSystem.mk_ordinaryProjection`,
  `Module.End.FiniteQuotientSystem.eq_ordinaryProjection_iff`: `e` is the unique endomorphism
  with these reductions.
* `Module.End.FiniteQuotientSystem.ordinaryProjection_apply_sModEq_pow_factorial`,
  `Module.End.FiniteQuotientSystem.tendsto_pow_factorial_apply`: `U ^ n ! x ≡ e x` modulo `J i`
  once `n ≥ Nat.card (M ⧸ J i)`, so `U ^ n ! x → e x` in the inverse-limit topology.
* `Module.End.FiniteQuotientSystem.isIdempotentElem_ordinaryProjection`,
  `Module.End.FiniteQuotientSystem.commute_ordinaryProjection`,
  `Module.End.FiniteQuotientSystem.le_comap_ordinaryProjection`: `e` is an idempotent commuting
  with `U` and preserving every `J i`.
* `Module.End.FiniteQuotientSystem.range_ordinaryProjection_mem_invtSubmodule`,
  `Module.End.FiniteQuotientSystem.ker_ordinaryProjection_mem_invtSubmodule`,
  `Module.End.FiniteQuotientSystem.isClosed_range_ordinaryProjection`,
  `Module.End.FiniteQuotientSystem.isClosed_ker_ordinaryProjection`: the ordinary part `range e`
  and the non-ordinary part `ker e` are `U`-stable and closed in the inverse-limit topology.
* `Module.End.FiniteQuotientSystem.bijOn_range_ordinaryProjection`,
  `Module.End.FiniteQuotientSystem.apply_mem_submodule_iff_of_mem_range`: `U` is bijective on the
  ordinary part `range e`, with continuous inverse.
* `Module.End.FiniteQuotientSystem.mem_ker_ordinaryProjection_iff`,
  `Module.End.FiniteQuotientSystem.pow_apply_mem_of_mem_ker`: `U` is topologically nilpotent on
  the non-ordinary part `ker e`, and `ker e` consists exactly of such vectors.
* `Module.End.FiniteQuotientSystem.eq_ordinaryProjection_of_isIdempotentElem`: uniqueness of the
  ordinary decomposition. An idempotent preserving every `J i`, with `U` surjective on its range
  and topologically nilpotent on its kernel, is `e`.
* `Module.End.FiniteQuotientSystem.ordinaryProjection_comp_eq_comp_ordinaryProjection`:
  naturality for equivariant linear maps that are continuous for the two systems. In particular
  `e` does not depend on the system among comparable ones
  (`Module.End.FiniteQuotientSystem.ordinaryProjection_eq_of_forall_exists_le`), and agrees with
  the finite ordinary projector when `M` is finite
  (`Module.End.FiniteQuotientSystem.ordinaryProjection_eq_of_finite`).
* `Module.End.FiniteQuotientSystem.map_range_ordinaryProjection_of_exact`,
  `Module.End.FiniteQuotientSystem.map_range_ordinaryProjection_of_surjective` and their kernel
  versions: taking ordinary and non-ordinary parts is exact on equivariant exact sequences of
  modules with finite quotient systems and continuous maps.
* `Module.End.FiniteQuotientSystem.ordinaryProjection_eq_one_iff`,
  `Module.End.FiniteQuotientSystem.ordinaryProjection_eq_zero_iff`: `e = 1` exactly when `U` is
  invertible, and `e = 0` exactly when `U` is topologically nilpotent.

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. ÉNS (4) 19 (1986),
  §1, (1.17a)–(1.17b).
* C. Khare and J. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), §2.4, Lemmas 2.10 and 2.11 and their proofs.
-/

public section

open Filter Function LinearMap Nat Topology

namespace Module.End.FiniteQuotientSystem

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {U : Module.End R M} {ι : Type*} (h : U.FiniteQuotientSystem ι)

/-- The transition maps of a finite quotient system intertwine the ordinary projectors of the
induced endomorphisms of the finite quotients. -/
theorem factor_ordinaryProjection_mapQ {i j : ι} (hij : h.submodule i ≤ h.submodule j)
    (z : M ⧸ h.submodule i) :
    Submodule.factor hij ((h.mapQ i).ordinaryProjection z) =
      (h.mapQ j).ordinaryProjection (Submodule.factor hij z) :=
  (ordinaryProjection_apply_comm (LinearMap.ext fun z ↦ (h.factor_mapQ hij z).symm) z).symm

/-- Hida's ordinary projector `e = lim_n U ^ n !` of an endomorphism `U` of a module with a finite
quotient system `(J i)`: the endomorphism whose reduction modulo each `J i` is the ordinary
projector of the endomorphism of the finite module `M ⧸ J i` induced by `U`. -/
noncomputable def ordinaryProjection : Module.End R M :=
  h.limitEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun i ↦ (h.mapQ i).ordinaryProjection ∘ₗ (h.submodule i).mkQ).codRestrict
      h.limit fun x ↦ h.mem_limit.2 fun i j hij ↦ by
        simp [h.factor_ordinaryProjection_mapQ hij]

/-- The reduction of the ordinary projector modulo `J i` is the ordinary projector of the
endomorphism of `M ⧸ J i` induced by `U`. -/
@[simp]
theorem mk_ordinaryProjection (i : ι) (x : M) :
    (Submodule.Quotient.mk (h.ordinaryProjection x) : M ⧸ h.submodule i) =
      (h.mapQ i).ordinaryProjection (Submodule.Quotient.mk x) := by
  simp [ordinaryProjection]

/-- The ordinary projector intertwines the quotient map `M → M ⧸ J i` with the ordinary projector
of the induced endomorphism of `M ⧸ J i`. -/
theorem mkQ_comp_ordinaryProjection (i : ι) :
    (h.submodule i).mkQ ∘ₗ h.ordinaryProjection =
      (h.mapQ i).ordinaryProjection ∘ₗ (h.submodule i).mkQ :=
  LinearMap.ext (h.mk_ordinaryProjection i)

/-- The ordinary projector is the only endomorphism of `M` reducing modulo every `J i` to the
ordinary projector of the induced endomorphism of `M ⧸ J i`. -/
theorem eq_ordinaryProjection_iff {e : Module.End R M} :
    e = h.ordinaryProjection ↔ ∀ i x, (Submodule.Quotient.mk (e x) : M ⧸ h.submodule i) =
      (h.mapQ i).ordinaryProjection (Submodule.Quotient.mk x) := by
  refine ⟨fun he i x ↦ he ▸ h.mk_ordinaryProjection i x, fun he ↦ LinearMap.ext fun x ↦
    h.eq_iff_forall_sModEq.2 fun i ↦ ?_⟩
  rw [SModEq.def, he, mk_ordinaryProjection]

/-- The factorial powers of `U` agree with the ordinary projector modulo `J i` from the
cardinality of `M ⧸ J i` on, uniformly in `x`. -/
theorem ordinaryProjection_apply_sModEq_pow_factorial {i : ι} {n : ℕ}
    (hn : Nat.card (M ⧸ h.submodule i) ≤ n) (x : M) :
    h.ordinaryProjection x ≡ (U ^ n !) x [SMOD h.submodule i] := by
  rw [SModEq.def, mk_ordinaryProjection, ordinaryProjection_eq_pow_factorial hn, mapQ_pow_mk]

/-- The factorial powers `U ^ n ! x` converge to the ordinary projection `e x` in the
inverse-limit topology. -/
theorem tendsto_pow_factorial_apply (x : M) :
    Tendsto (fun n ↦ (U ^ n !) x) atTop (@nhds M h.topology (h.ordinaryProjection x)) := by
  let _ : ∀ i, TopologicalSpace (M ⧸ h.submodule i) := fun _ ↦ ⊥
  have _ : ∀ i, DiscreteTopology (M ⧸ h.submodule i) := fun _ ↦ ⟨rfl⟩
  rw [topology_eq_induced_pi, nhds_induced, tendsto_comap_iff]
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [eventually_ge_atTop (Nat.card (M ⧸ h.submodule i))] with n hn
  exact (h.ordinaryProjection_apply_sModEq_pow_factorial hn x).symm

/-- The ordinary projector fixes its own values: `e (e x) = e x`. -/
@[simp]
theorem ordinaryProjection_ordinaryProjection_apply (x : M) :
    h.ordinaryProjection (h.ordinaryProjection x) = h.ordinaryProjection x :=
  h.eq_iff_forall_sModEq.2 fun i ↦ by
    rw [SModEq.def, mk_ordinaryProjection, mk_ordinaryProjection,
      Module.End.ordinaryProjection_ordinaryProjection_apply]

/-- The ordinary projector is idempotent. -/
theorem isIdempotentElem_ordinaryProjection : IsIdempotentElem h.ordinaryProjection :=
  LinearMap.ext h.ordinaryProjection_ordinaryProjection_apply

/-- The ordinary projector commutes with `U`. -/
theorem commute_ordinaryProjection : Commute U h.ordinaryProjection :=
  LinearMap.ext fun x ↦ h.eq_iff_forall_sModEq.2 fun i ↦ by
    rw [SModEq.def, mul_apply_eq_comp, mul_apply_eq_comp, ← mapQ_mk, mk_ordinaryProjection,
      mk_ordinaryProjection, ← mapQ_mk]
    exact LinearMap.congr_fun (h.mapQ i).commute_ordinaryProjection.eq _

/-- The ordinary part is `U`-stable. -/
theorem range_ordinaryProjection_mem_invtSubmodule :
    range h.ordinaryProjection ∈ U.invtSubmodule :=
  (h.isIdempotentElem_ordinaryProjection.commute_iff.1 h.commute_ordinaryProjection.symm).1

/-- The non-ordinary part is `U`-stable. -/
theorem ker_ordinaryProjection_mem_invtSubmodule :
    ker h.ordinaryProjection ∈ U.invtSubmodule :=
  (h.isIdempotentElem_ordinaryProjection.commute_iff.1 h.commute_ordinaryProjection.symm).2

/-- The ordinary projector preserves every member of the system. -/
theorem le_comap_ordinaryProjection (i : ι) :
    h.submodule i ≤ (h.submodule i).comap h.ordinaryProjection := fun x hx ↦ by
  rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero, mk_ordinaryProjection,
    (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]

/-- The ordinary projector is continuous for the inverse-limit topology. -/
theorem continuous_ordinaryProjection :
    Continuous[h.topology, h.topology] h.ordinaryProjection :=
  h.continuous_of_forall_exists_le_comap h _ fun i ↦ ⟨i, h.le_comap_ordinaryProjection i⟩

/-- The ordinary part is closed in the inverse-limit topology. -/
theorem isClosed_range_ordinaryProjection :
    IsClosed[h.topology] (range h.ordinaryProjection : Set M) := by
  let _ := h.topology
  have _ := h.t2Space
  have hset : (range h.ordinaryProjection : Set M) = {x | h.ordinaryProjection x = x} :=
    Set.ext fun _ ↦ h.isIdempotentElem_ordinaryProjection.mem_range_iff
  rw [hset]
  exact isClosed_eq h.continuous_ordinaryProjection continuous_id

/-- The non-ordinary part is closed in the inverse-limit topology. -/
theorem isClosed_ker_ordinaryProjection :
    IsClosed[h.topology] (ker h.ordinaryProjection : Set M) := by
  let _ := h.topology
  have _ := h.t2Space
  exact isClosed_singleton.preimage h.continuous_ordinaryProjection

/-- A vector lies in the ordinary part exactly when each of its residues lies in the ordinary
part of the corresponding finite quotient. -/
theorem mem_range_ordinaryProjection_iff {x : M} :
    x ∈ range h.ordinaryProjection ↔
      ∀ i, (Submodule.Quotient.mk x : M ⧸ h.submodule i) ∈ range (h.mapQ i).ordinaryProjection := by
  simp_rw [h.isIdempotentElem_ordinaryProjection.mem_range_iff,
    Module.End.isIdempotentElem_ordinaryProjection.mem_range_iff, h.eq_iff_forall_sModEq,
    SModEq.def, mk_ordinaryProjection]

/-- A vector lies in the non-ordinary part exactly when `U` is topologically nilpotent on it: for
every `i`, some power of `U` maps it into `J i`. -/
theorem mem_ker_ordinaryProjection_iff {x : M} :
    x ∈ ker h.ordinaryProjection ↔ ∀ i, ∃ k, (U ^ k) x ∈ h.submodule i := by
  rw [LinearMap.mem_ker, h.eq_iff_forall_sModEq]
  refine forall_congr' fun i ↦ ?_
  rw [SModEq.def, mk_ordinaryProjection, Submodule.Quotient.mk_zero, ← LinearMap.mem_ker,
    Module.End.mem_ker_ordinaryProjection_iff]
  simp [Submodule.Quotient.mk_eq_zero]

/-- On the non-ordinary part, `U ^ n` maps into `J i` as soon as `n ≥ Nat.card (M ⧸ J i)`. -/
theorem pow_apply_mem_of_mem_ker {x : M} (hx : x ∈ ker h.ordinaryProjection) {i : ι} {n : ℕ}
    (hn : Nat.card (M ⧸ h.submodule i) ≤ n) : (U ^ n) x ∈ h.submodule i := by
  have hx' : (Submodule.Quotient.mk x : M ⧸ h.submodule i) ∈
      ker (h.mapQ i).ordinaryProjection := by
    rw [LinearMap.mem_ker, ← mk_ordinaryProjection, LinearMap.mem_ker.mp hx,
      Submodule.Quotient.mk_zero]
  rw [Module.End.ker_ordinaryProjection, LinearMap.mem_ker] at hx'
  rw [← Submodule.Quotient.mk_eq_zero, ← mapQ_pow_mk]
  exact pow_map_zero_of_le hn hx'

/-- `U` restricts to a bijection of the ordinary part. -/
theorem bijOn_range_ordinaryProjection :
    Set.BijOn U (range h.ordinaryProjection) (range h.ordinaryProjection) := by
  refine ⟨?_, fun x hx y hy hxy ↦ h.eq_iff_forall_sModEq.2 fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨U y, (LinearMap.congr_fun h.commute_ordinaryProjection.eq y).symm⟩
  · refine (h.mapQ i).bijOn_range_ordinaryProjection.injOn
      (h.mem_range_ordinaryProjection_iff.1 hx i) (h.mem_range_ordinaryProjection_iff.1 hy i) ?_
    simp only [mapQ_mk, hxy]
  -- the preimages of `x` in the ordinary parts of the finite quotients are compatible
  choose y hy hUy using fun i ↦ (h.mapQ i).bijOn_range_ordinaryProjection.surjOn
    (h.mem_range_ordinaryProjection_iff.1 hx i)
  have hcompat : y ∈ h.limit := h.mem_limit.2 fun i j hij ↦ by
    refine (h.mapQ j).bijOn_range_ordinaryProjection.injOn ?_ (hy j) ?_
    · exact map_range_ordinaryProjection_le (f := Submodule.factor hij)
        (LinearMap.ext fun z ↦ (h.factor_mapQ hij z).symm) ⟨y i, hy i, rfl⟩
    · rw [← h.factor_mapQ hij, hUy i, hUy j]
      exact Submodule.factor_mk hij x
  refine ⟨h.limitEquiv.symm ⟨y, hcompat⟩, ?_, ?_⟩
  · refine h.mem_range_ordinaryProjection_iff.2 fun i ↦ ?_
    rw [mk_limitEquiv_symm_apply]
    exact hy i
  · refine h.eq_iff_forall_sModEq.2 fun i ↦ ?_
    rw [SModEq.def, ← mapQ_mk, mk_limitEquiv_symm_apply]
    exact hUy i

/-- The inverse of `U` on the ordinary part is continuous: an ordinary vector lies in `J i` as
soon as its image under `U` does. -/
theorem apply_mem_submodule_iff_of_mem_range {x : M} (hx : x ∈ range h.ordinaryProjection)
    (i : ι) : U x ∈ h.submodule i ↔ x ∈ h.submodule i := by
  refine ⟨fun hUx ↦ ?_, fun hx' ↦ h.le_comap i hx'⟩
  rw [← Submodule.Quotient.mk_eq_zero] at hUx ⊢
  refine (h.mapQ i).bijOn_range_ordinaryProjection.injOn
    (h.mem_range_ordinaryProjection_iff.1 hx i) (zero_mem _) ?_
  rw [mapQ_mk, hUx, map_zero]

/-- Uniqueness of the ordinary decomposition: an idempotent `e` preserving every `J i`, such that
`U` maps its range onto a set containing it and is topologically nilpotent on its kernel, is the
ordinary projector. -/
theorem eq_ordinaryProjection_of_isIdempotentElem {e : Module.End R M} (he : IsIdempotentElem e)
    (hJ : ∀ i, h.submodule i ≤ (h.submodule i).comap e) (hA : range e ≤ (range e).map U)
    (hB : ∀ x ∈ ker e, ∀ i, ∃ k, (U ^ k) x ∈ h.submodule i) :
    e = h.ordinaryProjection := by
  have hee : ∀ y, e (e y) = e y := LinearMap.congr_fun he.eq
  refine h.eq_ordinaryProjection_iff.2 fun i x ↦ ?_
  -- the reduction `e i` of `e` modulo `J i` is an idempotent whose range and kernel satisfy the
  -- hypotheses of the uniqueness of the finite ordinary decomposition
  set ei := (h.submodule i).mapQ (h.submodule i) e (hJ i)
  have hei : IsIdempotentElem ei := Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
    simp [ei, hee]
  have hA' : range ei ≤ (range ei).map (h.mapQ i) := by
    rintro _ ⟨z, rfl⟩
    induction z using Submodule.Quotient.induction_on with | H y => ?_
    obtain ⟨w, ⟨w', rfl⟩, hw⟩ := hA (mem_range_self e y)
    exact ⟨ei (Submodule.Quotient.mk w'), mem_range_self _ _, by simp [ei, hw]⟩
  have hB' : ∀ z ∈ ker ei, ∃ k, (h.mapQ i ^ k) z = 0 := by
    intro z hz
    induction z using Submodule.Quotient.induction_on with | H y => ?_
    have hey : e y ∈ h.submodule i := by
      simpa [ei, Submodule.Quotient.mk_eq_zero] using hz
    obtain ⟨k, hk⟩ := hB (y - e y) (by simp [hee]) i
    refine ⟨k, ?_⟩
    rw [mapQ_pow_mk, Submodule.Quotient.mk_eq_zero]
    simpa using add_mem hk (h.submodule i |>.le_comap_pow_of_le_comap (h.le_comap i) k hey)
  have heq : ei = (h.mapQ i).ordinaryProjection := by
    rw [hei.ext_iff Module.End.isIdempotentElem_ordinaryProjection,
      range_ordinaryProjection_eq_of_isCompl hei.isCompl hA' hB',
      ker_ordinaryProjection_eq_of_isCompl hei.isCompl hA' hB']
    exact ⟨rfl, rfl⟩
  rw [← heq, Submodule.mapQ_apply]

section Naturality

variable {V : Module.End R N} {κ : Type*} (h' : V.FiniteQuotientSystem κ)

/-- Naturality of the ordinary projector: a linear map intertwining `U` and `V` that is
continuous for the two systems, in that every member of the target system contains the image of
some member of the source system, intertwines their ordinary projectors. -/
theorem ordinaryProjection_comp_eq_comp_ordinaryProjection {f : M →ₗ[R] N}
    (hfU : V ∘ₗ f = f ∘ₗ U) (hf : ∀ k, ∃ i, h.submodule i ≤ (h'.submodule k).comap f) :
    h'.ordinaryProjection ∘ₗ f = f ∘ₗ h.ordinaryProjection := by
  refine LinearMap.ext fun x ↦ h'.eq_iff_forall_sModEq.2 fun k ↦ ?_
  obtain ⟨i, hi⟩ := hf k
  have hVU : ∀ y, V (f y) = f (U y) := LinearMap.congr_fun hfU
  -- the map `M ⧸ J i → N ⧸ K k` induced by `f` intertwines the induced endomorphisms
  have hg : h'.mapQ k ∘ₗ (h.submodule i).mapQ (h'.submodule k) f hi =
      (h.submodule i).mapQ (h'.submodule k) f hi ∘ₗ h.mapQ i :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
      simp [hVU y]
  have := ordinaryProjection_apply_comm hg (Submodule.Quotient.mk x)
  rw [Submodule.mapQ_apply, ← mk_ordinaryProjection, ← mk_ordinaryProjection,
    Submodule.mapQ_apply] at this
  rw [SModEq.def, LinearMap.comp_apply, LinearMap.comp_apply, this]

/-- Naturality of the ordinary projector, applied form. -/
theorem ordinaryProjection_apply_comm {f : M →ₗ[R] N} (hfU : V ∘ₗ f = f ∘ₗ U)
    (hf : ∀ k, ∃ i, h.submodule i ≤ (h'.submodule k).comap f) (x : M) :
    h'.ordinaryProjection (f x) = f (h.ordinaryProjection x) :=
  LinearMap.congr_fun (h.ordinaryProjection_comp_eq_comp_ordinaryProjection h' hfU hf) x

/-- An equivariant continuous linear map sends the ordinary part into the ordinary part. -/
theorem map_range_ordinaryProjection_le {f : M →ₗ[R] N} (hfU : V ∘ₗ f = f ∘ₗ U)
    (hf : ∀ k, ∃ i, h.submodule i ≤ (h'.submodule k).comap f) :
    (range h.ordinaryProjection).map f ≤ range h'.ordinaryProjection :=
  Submodule.map_le_iff_le_comap.2 (range_le_comap_range_of_comp_eq
    (h.ordinaryProjection_comp_eq_comp_ordinaryProjection h' hfU hf).symm)

/-- An equivariant continuous linear map sends the non-ordinary part into the non-ordinary
part. -/
theorem map_ker_ordinaryProjection_le {f : M →ₗ[R] N} (hfU : V ∘ₗ f = f ∘ₗ U)
    (hf : ∀ k, ∃ i, h.submodule i ≤ (h'.submodule k).comap f) :
    (ker h.ordinaryProjection).map f ≤ ker h'.ordinaryProjection :=
  Submodule.map_le_iff_le_comap.2 fun _ ↦ map_mem_ker_of_comp_eq f
    (h.ordinaryProjection_comp_eq_comp_ordinaryProjection h' hfU hf).symm

end Naturality

section Exactness

variable {P : Type*} [AddCommGroup P] [Module R P] {V : Module.End R N} {κ : Type*}
  (h' : V.FiniteQuotientSystem κ) {W : Module.End R P} {ν : Type*}
  (h'' : W.FiniteQuotientSystem ν)

/-- Exactness of profinite ordinary parts: for an exact sequence `N → M → P` whose first map `f`
intertwines `V` and `U` and is continuous for the two systems, the ordinary vectors of `M` killed
by `g` are the images of ordinary vectors of `N`. -/
theorem map_range_ordinaryProjection_of_exact {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hfg : Exact f g)
    (hfU : U ∘ₗ f = f ∘ₗ V) (hf : ∀ i, ∃ k, h'.submodule k ≤ (h.submodule i).comap f) :
    (range h'.ordinaryProjection).map f = ker g ⊓ range h.ordinaryProjection :=
  h.isIdempotentElem_ordinaryProjection.map_range_of_exact hfg
    (h'.ordinaryProjection_comp_eq_comp_ordinaryProjection h hfU hf)

/-- Exactness of profinite non-ordinary parts: for an exact sequence `N → M → P` whose first map
`f` intertwines `V` and `U` and is continuous for the two systems, the non-ordinary vectors of `M`
killed by `g` are the images of non-ordinary vectors of `N`. -/
theorem map_ker_ordinaryProjection_of_exact {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hfg : Exact f g)
    (hfU : U ∘ₗ f = f ∘ₗ V) (hf : ∀ i, ∃ k, h'.submodule k ≤ (h.submodule i).comap f) :
    (ker h'.ordinaryProjection).map f = ker g ⊓ ker h.ordinaryProjection :=
  h'.isIdempotentElem_ordinaryProjection.map_ker_of_exact hfg
    (h'.ordinaryProjection_comp_eq_comp_ordinaryProjection h hfU hf)

/-- A surjection intertwining `U` and `W`, continuous for the two systems, maps the ordinary part
of `M` onto the ordinary part of `P`. -/
theorem map_range_ordinaryProjection_of_surjective {g : M →ₗ[R] P} (hg : Surjective g)
    (hgU : W ∘ₗ g = g ∘ₗ U) (hgc : ∀ k, ∃ i, h.submodule i ≤ (h''.submodule k).comap g) :
    (range h.ordinaryProjection).map g = range h''.ordinaryProjection :=
  map_range_eq_range_of_comp_eq _ hg
    (h.ordinaryProjection_comp_eq_comp_ordinaryProjection h'' hgU hgc)

/-- A surjection intertwining `U` and `W`, continuous for the two systems, maps the non-ordinary
part of `M` onto the non-ordinary part of `P`. -/
theorem map_ker_ordinaryProjection_of_surjective {g : M →ₗ[R] P} (hg : Surjective g)
    (hgU : W ∘ₗ g = g ∘ₗ U) (hgc : ∀ k, ∃ i, h.submodule i ≤ (h''.submodule k).comap g) :
    (ker h.ordinaryProjection).map g = ker h''.ordinaryProjection :=
  h.isIdempotentElem_ordinaryProjection.map_ker_of_surjective hg
    (h.ordinaryProjection_comp_eq_comp_ordinaryProjection h'' hgU hgc)

end Exactness

/-- The ordinary projector does not depend on the finite quotient system, among systems one of
which is finer than the other. -/
theorem ordinaryProjection_eq_of_forall_exists_le {κ : Type*} (h' : U.FiniteQuotientSystem κ)
    (hle : ∀ k, ∃ i, h.submodule i ≤ h'.submodule k) :
    h'.ordinaryProjection = h.ordinaryProjection := by
  simpa using h.ordinaryProjection_comp_eq_comp_ordinaryProjection h' (f := LinearMap.id) rfl hle

/-- On a module that is finite as a set, the ordinary projector of any finite quotient system is
the ordinary projector of `U` as an endomorphism of a finite module. -/
theorem ordinaryProjection_eq_of_finite [Finite M] :
    h.ordinaryProjection = U.ordinaryProjection :=
  (h.eq_ordinaryProjection_iff.2 fun i x ↦
    (Module.End.ordinaryProjection_apply_comm (f := (h.submodule i).mkQ)
      (LinearMap.ext (h.mapQ_mk i)) x).symm).symm

/-- The ordinary projector is the identity exactly when `U` is invertible. -/
theorem ordinaryProjection_eq_one_iff : h.ordinaryProjection = 1 ↔ IsUnit U := by
  refine ⟨fun he ↦ (Module.End.isUnit_iff U).2 ?_, fun hU ↦ ?_⟩
  · have hbij := h.bijOn_range_ordinaryProjection
    rw [he, Module.End.one_eq_id, range_id, Submodule.top_coe] at hbij
    exact Set.bijOn_univ.1 hbij
  · have hsurj := ((Module.End.isUnit_iff U).1 hU).surjective
    refine (h.eq_ordinaryProjection_iff.2 fun i x ↦ ?_).symm
    have hi : IsUnit (h.mapQ i) := by
      refine (Module.End.isUnit_iff _).2 (Finite.surjective_iff_bijective.1 fun z ↦ ?_)
      induction z using Submodule.Quotient.induction_on with | H y => ?_
      obtain ⟨w, rfl⟩ := hsurj y
      exact ⟨Submodule.Quotient.mk w, mapQ_mk _ _ _⟩
    rw [(Module.End.ordinaryProjection_eq_one_iff (U := h.mapQ i)).2 hi, one_apply_eq_self,
      one_apply_eq_self]

/-- The ordinary projector vanishes exactly when `U` is topologically nilpotent: for every `x`
and every `i`, some power of `U` maps `x` into `J i`. -/
theorem ordinaryProjection_eq_zero_iff :
    h.ordinaryProjection = 0 ↔ ∀ x i, ∃ k, (U ^ k) x ∈ h.submodule i := by
  rw [← LinearMap.ker_eq_top]
  simp only [Submodule.eq_top_iff', h.mem_ker_ordinaryProjection_iff]

end Module.End.FiniteQuotientSystem
