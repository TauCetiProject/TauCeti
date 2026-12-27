/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup

/-!
# Coset systems of `GL_n` over the finite adeles at a single place

Let `R` be a Dedekind domain with fraction field `K`, `v` a finite place and `U` a subgroup of
`GL_n(𝔸_f)` (a level) that factors at `v`: there is a subgroup `L` of `GL_n(K_v)`, the local factor
of `U` at `v`, such that a matrix placed at `v`
(`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`) lies in `U` exactly when it lies in `L`,
and `U` contains the component at `v` of each of its elements, placed at `v`. Product levels such
as the mixed `K₀`/`K₁` levels of `GL₂` are of this form at every place.

For such a level, a coset system of a double coset `L g L` in `GL_n(K_v)` placed at `v` is a coset
system of `U g U`, for `g` placed at `v`
(`IsDedekindDomain.FiniteAdeleRing.isCosetSystem_ofAdicCompletionGL`). So the Hecke operators at
`v` of a level, and the number of cosets in their double cosets, are computed in `GL_n(K_v)`. The
projection to `GL_n(K_v)` retracts the embedding at `v`, sends `U` into `L`, and the elements of
`U` with component `1` at `v` commute with everything placed at `v`; this is the setting of
`Subgroup.IsCosetSystem.map_of_retraction`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.isCosetSystem_ofAdicCompletionGL`: a coset system of `L g L`,
  placed at `v`, is a coset system of `U g U`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1, for coset systems of double cosets.
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Coset systems at a single place.** Let `U` be a subgroup of `GL_n(𝔸_f)` and `L` one of
`GL_n(K_v)` such that a matrix placed at `v` lies in `U` exactly when it lies in `L`, and such that
`U` contains the component at `v` of each of its elements, placed at `v`. If the cosets
`reps i • L` are distinct and fill `L g L`, then the cosets of the `reps i` placed at `v` are
distinct and fill `U g U`, for `g` placed at `v`. -/
theorem isCosetSystem_ofAdicCompletionGL {v : HeightOneSpectrum R} {U : Subgroup (GL ι 𝔸ᶠ[R, K])}
    {L : Subgroup (GL ι (v.adicCompletion K))} (hL : ∀ g, ofAdicCompletionGL K v g ∈ U ↔ g ∈ L)
    (hU : ∀ k ∈ U, ofAdicCompletionGL K v
      (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) k) ∈ U)
    {g : GL ι (v.adicCompletion K)} {κ : Type*} {reps : κ → GL ι (v.adicCompletion K)}
    (h : L.IsCosetSystem L g reps) :
    U.IsCosetSystem U (ofAdicCompletionGL K v g) fun i ↦ ofAdicCompletionGL K v (reps i) := by
  refine h.map_of_retraction
    (r := GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))
    (map_proj_ofAdicCompletionGL_self v) (fun x hx ↦ (hL x).2 hx) (fun k hk ↦ (hL _).1 (hU k hk))
    fun k hk ↦ ?_
  -- an element of `U` with component `1` at `v` commutes with `g` placed at `v`
  obtain ⟨hk₁, hkU⟩ := Subgroup.mem_inf.1 hk
  have hc : Commute (ofAdicCompletionGL K v g) k :=
    commute_of_forall_map_proj_eq_one_or fun u ↦ by
      obtain rfl | hu := eq_or_ne u v
      · exact Or.inr (MonoidHom.mem_ker.1 hk₁)
      · exact Or.inl (map_proj_ofAdicCompletionGL_of_ne hu g)
  simpa only [hc.inv_mul_cancel] using hkU

end IsDedekindDomain.FiniteAdeleRing
