/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.QFactorial.Basic
public import TauCeti.RingTheory.Node.Threefold
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The threefold node is not ℚ-factorial

The threefold node `Z = V(xy - zw)` in affine four-space over a field is normal, but not
ℚ-factorial: no positive multiple of the plane `V(x, z)`, or of the plane `V(x, w)`, is a Cartier
divisor. Blowing up either plane gives a small resolution of `Z`, and the two resolutions are
related by the Atiyah flop.

This file proves that `Z` is not ℚ-factorial. That statement, unlike normality, holds over any
Noetherian domain `k`: the proof takes place in the local ring at the generic point of the vertex
section `x = y = z = w = 0`, which is a local ring of the node over the fraction field of `k`.

Both `x` and `z` vanish on the plane `V(x, z)`. Their restrictions to the plane `V(y, w)`, which
meets `V(x, z)` in the vertex section only, are its two coordinates, and these have no common
factor. A local equation of a multiple of `V(x, z)` at the generic point of the vertex section would
divide a power of each.

## Main definitions

* `TauCeti.NodeRing.plane k hj`: the plane `V(x, z)` or `V(x, w)`, as a prime divisor.

## Main results

* `TauCeti.NodeRing.not_isQCartier_plane`: no positive multiple of either plane is Cartier.
* `TauCeti.AlgebraicGeometry.not_isQFactorial_node`: the threefold node is not ℚ-factorial.

## References

* M. F. Atiyah, *On analytic surfaces with double points*, Proc. Roy. Soc. London Ser. A 247 (1958).
* J. Kollár, S. Mori, *Birational Geometry of Algebraic Varieties*, Chapter 6.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

namespace NodeRing

variable (k : Type u) [CommRing k] {j : Fin 4}

/-- The plane `V(x, z)` (for `j = 2`) or `V(x, w)` (for `j = 3`) in the threefold node over a
Noetherian domain, as a prime divisor. -/
noncomputable def plane [IsDomain k] [IsNoetherianRing k] (hj : j = 2 ∨ j = 3) :
    CodimensionOnePoint (Spec (.of (NodeRing k))) :=
  .ofMemMinimalPrimes (mem_nonZeroDivisors_of_ne_zero (coord_ne_zero (k := k) 0))
    (planeIdeal_mem_minimalPrimes hj)

/-- The prime ideal of a plane in the threefold node. -/
@[simp]
theorem asIdeal_plane [IsDomain k] [IsNoetherianRing k] (hj : j = 2 ∨ j = 3) :
    (plane k hj : Spec (.of (NodeRing k))).asIdeal = planeIdeal k j :=
  CodimensionOnePoint.asIdeal_ofMemMinimalPrimes _ _

/-- Restriction of functions on the threefold node to the plane on which `x` and the coordinate `j`
are free coordinates, and the two other coordinates vanish. -/
private theorem exists_restriction (hj : j = 2 ∨ j = 3) :
    ∃ r : NodeRing k →ₐ[k] MvPolynomial (Fin 2) k, r (coord k 0) = X 0 ∧ r (coord k j) = X 1 := by
  rcases hj with rfl | rfl
  · exact ⟨lift (X 0) 0 (X 1) 0 (by simp), by simp, by simp⟩
  · exact ⟨lift (X 0) 0 0 (X 1) (by simp), by simp, by simp⟩

/-- **The planes in the threefold node are not ℚ-Cartier**: over a Noetherian domain, no
positive multiple of the plane `V(x, z)` or `V(x, w)` is a Cartier divisor. -/
theorem not_isQCartier_plane [IsDomain k] [IsNoetherianRing k] (hj : j = 2 ∨ j = 3) :
    ¬SchemeWeilDivisor.IsQCartier (WeilDivisor.ofPoint (plane k hj)) := by
  obtain ⟨r, hr₀, hrj⟩ := exists_restriction k hj
  let R : CommRingCat := .of (NodeRing k)
  let B : CommRingCat := .of (MvPolynomial (Fin 2) k)
  let r' : R ⟶ B := CommRingCat.ofHom r.toRingHom
  -- the generic point of the zero section of the plane on which we restrict; its image is the
  -- generic point of the vertex section of the node
  have ho := isPrime_idealOfVars (Fin 2) k
  let o : Spec B := ⟨idealOfVars (Fin 2) k, ho⟩
  have hX (l : Fin 2) : X l ∈ idealOfVars (Fin 2) k := Ideal.mem_span_range_self
  have ho' : (Spec.map r' o).asIdeal = (idealOfVars (Fin 2) k).comap r := by
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe]
  have h : (plane k hj : Spec R) ⤳ Spec.map r' o := by
    refine (PrimeSpectrum.le_iff_specializes _ _).mp ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp ?_)
    rw [asIdeal_plane, ho', planeIdeal_def, Ideal.span_le]
    exact Set.pair_subset (Ideal.mem_comap.mpr (hr₀ ▸ hX 0)) (Ideal.mem_comap.mpr (hrj ▸ hX 1))
  have hmem {s : R} (hs : s ∈ planeIdeal k j) : StructureSheaf.toStalk R (Spec.map r' o) s ∈
      (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk (plane k hj : Spec R))).comap
        ((Spec R).presheaf.stalkSpecializes h).hom := by
    have hs' := (StructureSheaf.toStalk_mem_maximalIdeal_iff (plane k hj : Spec R) s).mpr
      (by rwa [asIdeal_plane])
    -- `(Spec R).presheaf` is the structure presheaf by definition
    refine Ideal.mem_comap.mpr ?_
    exact Set.mem_of_eq_of_mem (StructureSheaf.toStalk_stalkSpecializes_apply h s) hs'
  have hφ (s : R) : ((Spec.map r').stalkMap o).hom (StructureSheaf.toStalk R (Spec.map r' o) s) =
      algebraMap B ((Spec B).presheaf.stalk o) (r s) := by
    rw [StructureSheaf.algebraMap_stalk_Spec_apply]
    -- `(Spec R).presheaf` is the structure presheaf by definition, and `r'` is `r`
    exact stalkMap_toStalk_apply r' o s
  have : IsLocalization.AtPrime ((Spec B).presheaf.stalk o) (idealOfVars (Fin 2) k) :=
    StructureSheaf.isLocalization_atPrime_stalk_Spec B o
  -- the image point lies over the generic point of `Spec k`, so its local ring is normal
  have := (Spec.map r' o).isPrime
  have := StructureSheaf.isLocalization_atPrime_stalk_Spec R (Spec.map r' o)
  have : IsIntegrallyClosed ((Spec R).presheaf.stalk (Spec.map r' o)) :=
    isIntegrallyClosed_of_isLocalization_atPrime k (Spec.map r' o).asIdeal (fun c hc ↦ by
      rw [ho', Ideal.mem_comap, RingHom.coe_coe, AlgHom.commutes, MvPolynomial.algebraMap_eq] at hc
      simpa using (C_mem_pow_idealOfVars_iff 1 c).mp (by simpa using hc)) _
  have hx : Prime (((Spec.map r').stalkMap o).hom
      (StructureSheaf.toStalk R (Spec.map r' o) (coord k 0))) := by
    rw [hφ, hr₀]
    exact prime_algebraMap_X _ 0
  refine SchemeWeilDivisor.not_isQCartier_ofPoint_of_prime_of_not_dvd h
    ((Spec.map r').stalkMap o).hom (hmem (coord_mem_planeIdeal_iff.mpr (.inl rfl)))
    (hmem (coord_mem_planeIdeal_iff.mpr (.inr rfl))) hx (IsRegular.of_ne_zero hx.ne_zero).left ?_
  rw [hφ, hφ, hr₀, hrj]
  exact (algebraMap_X_dvd_algebraMap_X _).not.mpr zero_ne_one

end NodeRing

namespace AlgebraicGeometry

/-- **The threefold node is not ℚ-factorial**: the scheme `xy = zw` over a Noetherian domain, for
instance over a field, has a Weil divisor no positive multiple of which is Cartier. The planes
`V(x, z)` and `V(x, w)` are such divisors
(`TauCeti.NodeRing.not_isQCartier_plane`). -/
theorem not_isQFactorial_node (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] :
    ¬IsQFactorial (Spec (.of (NodeRing k))) :=
  fun h ↦ NodeRing.not_isQCartier_plane k (.inl rfl) (isQFactorial_iff_forall_isQCartier.mp h _)

end AlgebraicGeometry

end TauCeti
