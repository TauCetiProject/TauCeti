/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Factor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.LocalFactor

/-!
# Checks for the local factors of the adelic congruence levels

Let `R` be a Dedekind domain with fraction field `K`, and let
`ι_v : GL₂(K_v) → GL₂(𝔸_f)` be `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL K v`. This file
checks the local factors `ι_v⁻¹(K₀(N))`, `ι_v⁻¹(K₁(N))` and `ι_v⁻¹(K(N))`.

* For `N ≠ 0` all three are open and compact when the residue field at `v` is finite.
* For `N = R` all three are `GL₂(𝒪_v)`.
* At a place `v ∣ N` the upper unipotent `[[1, 1], [0, 1]]` lies in the local factor of `K₁(N)` but
  not in that of `K(N)`, and the lower unipotent `[[1, 0], [1, 1]]` lies in neither.
* The local factors at two distinct places are independent, whether or not the places lie over
  the same rational prime: for `N = vᵃ wᵇ` they are `K₀(𝔭_vᵃ)` and `K₀(𝔭_wᵇ)`. In particular
  the local factor of `K₀(w)` at `v` is full.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Examples.LocalCongruenceLevel

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- For `N ≠ 0` and a finite residue field at `v`, for instance over the ring of integers of a number
field, the local factors of `K₀(N)`, `K₁(N)` and `K(N)` are open and compact. -/
example {N : Ideal R} (hN : N ≠ ⊥) (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    (IsOpen ((level0 K N).comap (ofAdicCompletionGL K v) : Set (GL (Fin 2) (v.adicCompletion K))) ∧
      IsCompact ((level0 K N).comap (ofAdicCompletionGL K v) :
        Set (GL (Fin 2) (v.adicCompletion K)))) ∧
    (IsOpen ((level1 K N).comap (ofAdicCompletionGL K v) : Set (GL (Fin 2) (v.adicCompletion K))) ∧
      IsCompact ((level1 K N).comap (ofAdicCompletionGL K v) :
        Set (GL (Fin 2) (v.adicCompletion K)))) ∧
    (IsOpen ((principalLevel K (Fin 2) N).comap (ofAdicCompletionGL K v) :
        Set (GL (Fin 2) (v.adicCompletion K))) ∧
      IsCompact ((principalLevel K (Fin 2) N).comap (ofAdicCompletionGL K v) :
        Set (GL (Fin 2) (v.adicCompletion K)))) := by
  rw [comap_ofAdicCompletionGL_level0_eq_localLevel0 K hN,
    comap_ofAdicCompletionGL_level1_eq_localLevel1 K hN,
    comap_ofAdicCompletionGL_principalLevel_eq_localPrincipalLevel K (Fin 2) hN]
  exact ⟨⟨isOpen_localLevel0 K v _, isCompact_localLevel0 K v _⟩,
    ⟨isOpen_localLevel1 K v _, isCompact_localLevel1 K v _⟩,
    ⟨isOpen_localPrincipalLevel K (Fin 2) v _, isCompact_localPrincipalLevel K (Fin 2) v _⟩⟩

/-- For `N = R`, the local factors of `K₀(N)`, `K₁(N)` and `K(N)` are `GL₂(𝒪_v)`. -/
example (v : HeightOneSpectrum R) :
    (level0 K (⊤ : Ideal R)).comap (ofAdicCompletionGL K v) =
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
      (level1 K (⊤ : Ideal R)).comap (ofAdicCompletionGL K v) =
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
      (principalLevel K (Fin 2) (⊤ : Ideal R)).comap (ofAdicCompletionGL K v) =
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  have hv : ¬ (⊤ : Ideal R) ≤ v.asIdeal := fun h ↦ v.isPrime.ne_top (top_le_iff.1 h)
  exact ⟨comap_ofAdicCompletionGL_level0_of_not_le K hv,
    comap_ofAdicCompletionGL_level1_of_not_le K hv,
    comap_ofAdicCompletionGL_principalLevel_of_not_le K (Fin 2) hv⟩

variable {N : Ideal R} {v : HeightOneSpectrum R}

/-- The image of `1` is not in `N𝒪_v` when `v ∣ N`. -/
private theorem one_notMem_map (hv : N ≤ v.asIdeal) :
    (1 : v.adicCompletionIntegers K) ∉ N.map (algebraMap R (v.adicCompletionIntegers K)) := by
  rw [← Ideal.eq_top_iff_one, v.map_adicCompletionIntegers_eq_top_iff K]
  exact not_not_intro hv

/-- The upper unipotent `[[1, 1], [0, 1]]` lies in the local factor of `K₁(N)` at every place. -/
theorem upperRightHom_one_mem_comap_level1 (N : Ideal R) (v : HeightOneSpectrum R) :
    upperRightHom (1 : v.adicCompletion K) ∈ (level1 K N).comap (ofAdicCompletionGL K v) := by
  rw [comap_ofAdicCompletionGL_level1]
  exact ⟨upperRightHom 1, GL2K1.mem_iff.2 (by simp), by rw [map_upperRightHom, map_one]⟩

/-- At a place `v ∣ N`, the upper unipotent `[[1, 1], [0, 1]]` does not lie in the local factor of
`K(N)`. -/
theorem upperRightHom_one_notMem_comap_principalLevel (hv : N ≤ v.asIdeal) :
    upperRightHom (1 : v.adicCompletion K) ∉
      (principalLevel K (Fin 2) N).comap (ofAdicCompletionGL K v) := by
  have h : upperRightHom (1 : v.adicCompletion K) =
      GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype (upperRightHom 1) := by
    rw [map_upperRightHom, map_one (v.adicCompletionIntegers K).subtype]
  rw [comap_ofAdicCompletionGL_principalLevel, h,
    Subgroup.mem_map_iff_mem (map_injective Subtype.val_injective), mem_ker_map_quotientMk_iff]
  exact fun h ↦ one_notMem_map K hv (by simpa using h 0 1)

/-- At a place `v ∣ N`, the lower unipotent `[[1, 0], [1, 1]]` does not lie in the local factor of
`K₀(N)`. -/
theorem lowerUnipotent_notMem_comap_level0 (hv : N ≤ v.asIdeal) :
    mkOfDetNeZero !![(1 : v.adicCompletion K), 0; 1, 1] (by simp) ∉
      (level0 K N).comap (ofAdicCompletionGL K v) := by
  rw [comap_ofAdicCompletionGL_level0]
  rintro ⟨g, hg, h⟩
  have h10 : (g : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K)) 1 0 = 1 :=
    Subtype.ext (by simpa using congrArg (fun x : GL (Fin 2) (v.adicCompletion K) ↦ x.val 1 0) h)
  exact one_notMem_map K hv (h10 ▸ GL2K0.mem_iff.1 hg)

/-- At a place `v ∣ N`, the lower unipotent `[[1, 0], [1, 1]]` lies in the local factor neither of
`K₁(N)` nor of `K(N)`. -/
example (hv : N ≤ v.asIdeal) :
    mkOfDetNeZero !![(1 : v.adicCompletion K), 0; 1, 1] (by simp) ∉
        (level1 K N).comap (ofAdicCompletionGL K v) ∧
      mkOfDetNeZero !![(1 : v.adicCompletion K), 0; 1, 1] (by simp) ∉
        (principalLevel K (Fin 2) N).comap (ofAdicCompletionGL K v) :=
  ⟨fun h ↦ lowerUnipotent_notMem_comap_level0 K hv (level1_le_level0 K N h),
    fun h ↦ lowerUnipotent_notMem_comap_level0 K hv
      (level1_le_level0 K N (principalLevel_le_level1 K N h))⟩

/-- **Independence of the local factors**: for distinct places `v` and `w`, the local factor of
`K₀(vᵃ wᵇ)` at `v` is `K₀(𝔭_vᵃ)`, whatever `b` is. -/
theorem comap_ofAdicCompletionGL_level0_pow_mul_pow {v w : HeightOneSpectrum R} (h : v ≠ w)
    (a b : ℕ) :
    (level0 K (v.asIdeal ^ a * w.asIdeal ^ b)).comap (ofAdicCompletionGL K v) =
      localLevel0 K v a := by
  have hw : (w.asIdeal ^ b).map (algebraMap R (v.adicCompletionIntegers K)) = ⊤ := by
    rw [Ideal.map_pow, (v.map_adicCompletionIntegers_eq_top_iff K).2 fun hwv ↦
      h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hwv).symm), Ideal.top_pow]
  rw [comap_ofAdicCompletionGL_level0, Ideal.map_mul, hw, Ideal.mul_top, Ideal.map_pow,
    v.map_asIdeal_adicCompletionIntegers, localLevel0_def]

/-- For distinct places `v` and `w`, the local factor of `K₀(w)` at `v` is `GL₂(𝒪_v)`, although
the one at `w` is proper. -/
example {v w : HeightOneSpectrum R} (h : v ≠ w) :
    (level0 K w.asIdeal).comap (ofAdicCompletionGL K v) =
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
      mkOfDetNeZero !![(1 : w.adicCompletion K), 0; 1, 1] (by simp) ∉
        (level0 K w.asIdeal).comap (ofAdicCompletionGL K w) :=
  ⟨comap_ofAdicCompletionGL_level0_of_not_le K fun hwv ↦
      h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hwv).symm),
    lowerUnipotent_notMem_comap_level0 K le_rfl⟩

end TauCeti.Examples.LocalCongruenceLevel
