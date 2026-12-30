/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.QFactorial.Basic
public import TauCeti.RingTheory.Node.Threefold
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.AffineScheme.Height
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.RingTheory.Localization.Ideal

/-!
# The threefold node is not ℚ-factorial

The threefold node `Z = V(xy - zw)` in affine four-space over a field is normal, but not
ℚ-factorial: no positive multiple of the plane `V(x, z)`, or of the plane `V(x, w)`, is a Cartier
divisor. Blowing up either plane gives a small resolution of `Z`, and the two resolutions are
related by the Atiyah flop. The base may be any Noetherian domain, since the local ring at the
vertex sees only its fraction field.

For the proof, both `x` and `z` vanish on the plane `V(x, z)`. Their restrictions to the plane
`V(y, w)`, which meets `V(x, z)` in the vertex only, are its two coordinates, and these have no
common factor. A local equation of a multiple of `V(x, z)` at the vertex would divide a power of
each.

## Main definitions

* `TauCeti.nodeRing.plane k hj`: the plane `V(x, z)` or `V(x, w)`, as a prime divisor.

## Main results

* `TauCeti.nodeRing.not_isQCartier_plane`: no positive multiple of either plane is Cartier.
* `TauCeti.AlgebraicGeometry.not_isQFactorial_node`: the threefold node is not ℚ-factorial.

## References

* M. F. Atiyah, *On analytic surfaces with double points*, Proc. Roy. Soc. London Ser. A 247 (1958).
* J. Kollár, S. Mori, *Birational Geometry of Algebraic Varieties*, Chapter 6.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

namespace nodeRing

variable (k : Type u) [CommRing k] {j : Fin 4}

/-- The plane `V(x, z)` (for `j = 2`) or `V(x, w)` (for `j = 3`) in the threefold node over a
domain, as a prime divisor. -/
noncomputable def plane [IsDomain k] (hj : j = 2 ∨ j = 3) :
    CodimensionOnePoint (Spec (.of (nodeRing k))) :=
  ⟨⟨planeIdeal k j, isPrime_planeIdeal hj⟩,
    (idealHeight_eq_coheight (.of (nodeRing k)) _).symm.trans (height_planeIdeal hj)⟩

/-- The prime ideal of a plane in the threefold node. -/
@[simp]
theorem asIdeal_plane [IsDomain k] (hj : j = 2 ∨ j = 3) :
    (plane k hj : Spec (.of (nodeRing k))).asIdeal = planeIdeal k j :=
  (rfl)

/-- Restriction of functions on the threefold node to the plane on which `x` and the coordinate `j`
are free coordinates, and the two other coordinates vanish. -/
private theorem exists_restriction (hj : j = 2 ∨ j = 3) :
    ∃ r : nodeRing k →ₐ[k] MvPolynomial (Fin 2) k, r (coord k 0) = X 0 ∧ r (coord k j) = X 1 := by
  rcases hj with rfl | rfl
  · exact ⟨lift (X 0) 0 (X 1) 0 (by simp), by simp, by simp⟩
  · exact ⟨lift (X 0) 0 0 (X 1) (by simp), by simp, by simp⟩

/-- In the local ring of an affine space at the origin, a variable is a prime element. -/
private theorem prime_algebraMap_X [IsDomain k] {σ : Type*} (S : Type*) [CommRing S]
    [Algebra (MvPolynomial σ k) S] [(idealOfVars σ k).IsPrime]
    [IsLocalization.AtPrime S (idealOfVars σ k)] (i : σ) :
    Prime (algebraMap (MvPolynomial σ k) S (X i)) :=
  (IsLocalization.toLocalizationMap (idealOfVars σ k).primeCompl S).map_prime prime_X
    ((map_ne_zero_iff _ (IsLocalization.injective S
      (idealOfVars σ k).primeCompl_le_nonZeroDivisors)).mpr (X_ne_zero i))
    ((IsLocalization.AtPrime.isUnit_to_map_iff S (idealOfVars σ k) (X i)).not.mpr
      (not_not.mpr Ideal.mem_span_range_self))

/-- In the local ring of an affine space at the origin, a variable divides no other variable. -/
private theorem not_algebraMap_X_dvd [IsDomain k] {σ : Type*} (S : Type*) [CommRing S]
    [Algebra (MvPolynomial σ k) S] [(idealOfVars σ k).IsPrime]
    [IsLocalization.AtPrime S (idealOfVars σ k)] {i j : σ} (hij : i ≠ j) :
    ¬algebraMap (MvPolynomial σ k) S (X i) ∣ algebraMap (MvPolynomial σ k) S (X j) := by
  rw [IsLocalization.algebraMap_dvd_algebraMap_iff (idealOfVars σ k).primeCompl]
  rintro ⟨m, hm, h⟩
  refine (prime_X.dvd_or_dvd h).elim (fun h ↦ hm ?_) fun h ↦ hij (X_dvd_X.mp h)
  exact Ideal.mem_of_dvd _ h Ideal.mem_span_range_self

/-- **The planes in the threefold node are not ℚ-Cartier**: over a Noetherian domain, no
positive multiple of the plane `V(x, z)` or `V(x, w)` is a Cartier divisor. -/
theorem not_isQCartier_plane [IsDomain k] [IsNoetherianRing k] (hj : j = 2 ∨ j = 3) :
    ¬SchemeWeilDivisor.IsQCartier (WeilDivisor.ofPoint (plane k hj)) := by
  obtain ⟨r, hr₀, hrj⟩ := exists_restriction k hj
  let R : CommRingCat := .of (nodeRing k)
  let B : CommRingCat := .of (MvPolynomial (Fin 2) k)
  let r' : R ⟶ B := CommRingCat.ofHom r.toRingHom
  -- the origin of the plane on which we restrict; its image is the vertex of the node
  have ho := isPrime_idealOfVars (Fin 2) k
  let o : Spec B := ⟨idealOfVars (Fin 2) k, ho⟩
  have hX (l : Fin 2) : X l ∈ idealOfVars (Fin 2) k := Ideal.mem_span_range_self
  have h : (plane k hj : Spec R) ⤳ Spec.map r' o := by
    refine (PrimeSpectrum.le_iff_specializes _ _).mp (?_ : planeIdeal k j ≤ Ideal.comap r o.asIdeal)
    rw [planeIdeal_def, Ideal.span_le]
    exact Set.pair_subset (Ideal.mem_comap.mpr (hr₀ ▸ hX 0)) (Ideal.mem_comap.mpr (hrj ▸ hX 1))
  have hmem {s : R} (hs : s ∈ planeIdeal k j) : StructureSheaf.toStalk R (Spec.map r' o) s ∈
      (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk (plane k hj : Spec R))).comap
        ((Spec R).presheaf.stalkSpecializes h).hom := by
    have hs' := (StructureSheaf.toStalk_mem_maximalIdeal_iff (plane k hj : Spec R) s).mpr hs
    rwa [← StructureSheaf.toStalk_stalkSpecializes h] at hs'
  have hφ (s : R) : ((Spec.map r').stalkMap o).hom (StructureSheaf.toStalk R (Spec.map r' o) s) =
      algebraMap B ((Spec B).presheaf.stalk o) (r s) := by
    rw [StructureSheaf.algebraMap_stalk_Spec_apply]
    exact congr($(AlgebraicGeometry.stalkMap_toStalk r' o) s)
  have : IsLocalization.AtPrime ((Spec B).presheaf.stalk o) (idealOfVars (Fin 2) k) :=
    StructureSheaf.isLocalization_atPrime_stalk_Spec B o
  -- the vertex lies over the generic point of `Spec k`, so its local ring is normal
  have := (Spec.map r' o).isPrime
  have := StructureSheaf.isLocalization_atPrime_stalk_Spec R (Spec.map r' o)
  have : IsIntegrallyClosed ((Spec R).presheaf.stalk (Spec.map r' o)) :=
    isIntegrallyClosed_of_isLocalization_atPrime k (Spec.map r' o).asIdeal (fun c hc ↦ by
      have hc' : r (algebraMap k (nodeRing k) c) ∈ idealOfVars (Fin 2) k := hc
      rw [AlgHom.commutes, MvPolynomial.algebraMap_eq] at hc'
      simpa using (C_mem_pow_idealOfVars_iff 1 c).mp (by simpa using hc')) _
  refine SchemeWeilDivisor.not_isQCartier_ofPoint h ((Spec.map r').stalkMap o).hom
    (hmem (coord_mem_planeIdeal_iff.mpr (.inl rfl)))
    (hmem (coord_mem_planeIdeal_iff.mpr (.inr rfl))) ?_ ?_
  · rw [hφ, hr₀]
    exact prime_algebraMap_X k _ 0
  · rw [hφ, hφ, hr₀, hrj]
    exact not_algebraMap_X_dvd k _ zero_ne_one

end nodeRing

namespace AlgebraicGeometry

/-- **The threefold node is not ℚ-factorial**: the scheme `xy = zw` over a Noetherian domain, for
instance over a field, has a Weil divisor no positive multiple of which is
Cartier. The planes `V(x, z)` and `V(x, w)` are such divisors
(`TauCeti.nodeRing.not_isQCartier_plane`). -/
theorem not_isQFactorial_node (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] :
    ¬IsQFactorial (Spec (.of (nodeRing k))) :=
  fun h ↦ nodeRing.not_isQCartier_plane k (.inl rfl) (isQFactorial_iff_forall_isQCartier.mp h _)

end AlgebraicGeometry

end TauCeti
