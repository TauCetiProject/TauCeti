/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.End.AdicLocallyFinite
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Local finiteness after base change

Let `S` be an `R`-algebra and `I` the kernel of `R → S`, for instance the residue field `R ⧸ 𝔪`
of a local ring and its maximal ideal. For an endomorphism `T` of an `R`-module `M`, the base
change `S ⊗[R] T` acts on `S ⊗[R] M`, which is killed by `I`. This file compares local finiteness
of `T` for `I` with local finiteness of `S ⊗[R] T` for the zero ideal, which says that every orbit
of `S ⊗[R] T` spans a finitely generated `S`-submodule:

* if `T` is locally finite for `I`, then `S ⊗[R] T` is locally finite
  (`Module.End.IsLocallyFinite.baseChange`);
* if `R` is noetherian and `R → S` is surjective, so that `S ⊗[R] M = M ⧸ I M`, the converse holds
  (`Module.End.isLocallyFinite_baseChange_iff`), since local finiteness is detected modulo `I`.

Over a residue field, this is how the local finiteness of an endomorphism of a complete module is
read off from its action on the reduction, as in Pilloni's study of locally finite endomorphisms
of complete flat complexes.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Duke Math. J. 169 (2020), §§2.1 and 2.3.
-/

public section

open Submodule TensorProduct

namespace Module.End

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  {T : Module.End R M}

/-- The kernel `I` of `R → S` multiplies `M` into the kernel of `x ↦ 1 ⊗ x : M → S ⊗[R] M`. -/
private theorem ker_smul_top_le_ker_mk :
    RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) ≤
      LinearMap.ker (TensorProduct.mk R S M 1) :=
  smul_le.2 fun i hi m _ ↦ by
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, ← smul_tmul, Algebra.smul_def,
      RingHom.mem_ker.1 hi, zero_mul, zero_tmul]

/-- **Base change of a locally finite endomorphism.** If `T` is locally finite for the kernel `I`
of `R → S`, then every orbit of `S ⊗[R] T` spans a finitely generated `S`-submodule. -/
theorem IsLocallyFinite.baseChange (hT : T.IsLocallyFinite (RingHom.ker (algebraMap R S))) :
    IsLocallyFinite (T.baseChange S) ⊥ := by
  suffices h : ∀ w : S ⊗[R] M, ∃ P : Submodule S (S ⊗[R] M), P.FG ∧
      ∀ k, (T.baseChange S ^ k) w ∈ P from
    isLocallyFinite_iff.2 fun _ w ↦ (h w).imp fun _ hP ↦ ⟨hP.1, fun k ↦ mem_sup_left (hP.2 k)⟩
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul s v =>
    -- Modulo `I M`, which `x ↦ 1 ⊗ x` kills, the orbit of `v` lies in the span of a finite `t`.
    obtain ⟨N, ⟨t, rfl⟩, hv⟩ := isLocallyFinite_iff.1 hT 1 v
    refine ⟨span S (TensorProduct.mk R S M 1 '' t), fg_span (t.finite_toSet.image _),
      fun k ↦ ?_⟩
    have hk : (T ^ k) v ∈ span R (t : Set M) ⊔ LinearMap.ker (TensorProduct.mk R S M 1) :=
      sup_le_sup_left (ker_smul_top_le_ker_mk (S := S)) (span R (t : Set M)) (by simpa using hv k)
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.1 hk
    have hmk : (1 : S) ⊗ₜ[R] ((T ^ k) v) = TensorProduct.mk R S M 1 a := by
      rw [← hab, ← TensorProduct.mk_apply, map_add, LinearMap.mem_ker.1 hb, add_zero]
    have hpow : (T.baseChange S ^ k) (s ⊗ₜ[R] v) = s • ((1 : S) ⊗ₜ[R] ((T ^ k) v)) := by
      simp [← LinearMap.baseChange_pow, smul_tmul']
    rw [hpow, hmk]
    refine smul_mem _ s (span_le_restrictScalars R S _ ?_)
    rw [← map_span]
    exact mem_map_of_mem ha
  | add x y hx hy =>
    obtain ⟨P, hP, hx⟩ := hx
    obtain ⟨Q, hQ, hy⟩ := hy
    exact ⟨P ⊔ Q, hP.sup hQ, fun k ↦ by rw [map_add]; exact add_mem_sup (hx k) (hy k)⟩

/-- **Local finiteness is detected after base change to a quotient ring.** Let `R` be a
noetherian ring and `R → S` surjective with kernel `I`. An endomorphism `T` of an `R`-module is
locally finite for `I` exactly when every orbit of `S ⊗[R] T` spans a finitely generated
`S`-submodule. -/
theorem isLocallyFinite_baseChange_iff [IsNoetherianRing R]
    (hS : Function.Surjective (algebraMap R S)) :
    IsLocallyFinite (T.baseChange S) ⊥ ↔ T.IsLocallyFinite (RingHom.ker (algebraMap R S)) := by
  refine ⟨fun h ↦ isLocallyFinite_iff_forall_exists_fg_sup_smul_top.2 fun v ↦ ?_,
    fun h ↦ h.baseChange⟩
  -- An `S`-submodule `P` containing the orbit of `1 ⊗ v` is the image of a finitely generated
  -- `R`-submodule `N`, and `N` contains the orbit of `v` modulo `ker (x ↦ 1 ⊗ x) = I M`.
  obtain ⟨P, hP, hv⟩ := isLocallyFinite_iff.1 h 1 (TensorProduct.mk R S M 1 v)
  obtain ⟨N, hN, hNP⟩ := (hP.restrictScalars_of_surjective hS).exists_fg_map_eq_of_le_range
    (f := TensorProduct.mk R S M 1)
    (by simp [LinearMap.range_eq_top.2 (TensorProduct.mk_surjective R M S hS)])
  refine ⟨N, hN, fun k ↦ ?_⟩
  rw [← TensorProduct.ker_mk_one_of_surjective hS, ← comap_map_eq, mem_comap, hNP,
    restrictScalars_mem]
  have hpow : (T.baseChange S ^ k) (TensorProduct.mk R S M 1 v) =
      TensorProduct.mk R S M 1 ((T ^ k) v) := by
    simp [← LinearMap.baseChange_pow]
  have hk := hv k
  rw [hpow, pow_one, bot_smul, sup_bot_eq] at hk
  exact hk

end Module.End
