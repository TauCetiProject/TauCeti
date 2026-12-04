/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField

/-!
# No curve over the same field through the vertex of an anisotropic cone

Let `k` be a field and `a ∈ k` a non-square. The cone `Y = Spec k[x, w] / (x² - a w²)` has the
`k`-rational vertex `x = w = 0`, and the punctured cone `U = D(x) ∪ D(w)`, the complement of the
vertex, is dense in `Y`. Over `k(√a)` the equation factors as `(x - √a w)(x + √a w)`, but
neither factor is defined over `k`, so a geometrically integral `k`-curve mapping to `Y` cannot
follow either line. In fact every `k`-morphism `g : C ⟶ Y` from a geometrically
integral `k`-scheme `C` maps all of `C` to the vertex, so `g⁻¹(U)` is empty.

This shows that smoothness at the rational point cannot be dropped from
`AlgebraicGeometry.Scheme.Hom.exists_same_field_curve`: the cone is singular at its vertex, and
no geometrically integral curve over `k` through the vertex meets the dense open `U`. The only
`k`-point of the cone is the vertex, since `a` is not a square.

The argument works with global functions. If `g : C ⟶ Spec R` is a morphism over `k` and
`x, w ∈ R` satisfy `x² = a w²`, their pullbacks `u, v` to `C` satisfy `u² = a v²`. On a
geometrically integral `C`, the field `k` is algebraically closed in the function field of `C`
(`TauCeti.AlgebraicGeometry.isIntegrallyClosedIn_functionField_of_geometricallyIntegral`), so
`u / v` cannot be a square root of `a` there, which forces `u = v = 0`
(`TauCeti.AlgebraicGeometry.eq_zero_and_eq_zero_of_sq_eq_baseRingToGlobalSections_mul_sq`).
Hence `g` maps `C` into the zero locus of `x` and `w`. The density of `U` holds for every `a`:
the ring map `x ↦ √a T`, `w ↦ T` to the polynomial ring over an algebraic closure of `k` gives a
point of `U` which specializes to every point outside `U`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.range_subset_zeroLocus_of_sq_eq_algebraMap_mul_sq`: a morphism
  over `k` from a geometrically integral `k`-scheme to `Spec R` maps into the zero locus of any
  `x, w ∈ R` with `x² = a w²`, for `a` a non-square of `k`.
* `TauCeti.AlgebraicGeometry.dense_punctured_quadraticCone`: the punctured cone `D(x) ∪ D(w)` is
  dense in `Spec k[x, w] / (x² - a w²)`, for every `a`.
* `TauCeti.AlgebraicGeometry.preimage_punctured_quadraticCone_eq_bot`: for a non-square `a`, the
  preimage of the punctured cone under a `k`-morphism from a geometrically integral `k`-scheme is
  empty.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, arXiv:2103.09945v2, proofs of Corollary 5.2.7 and Proposition 5.3.5, where a curve
  through a rational point of a smooth chart meeting a dense open set is needed.
-/

public section

open CategoryTheory MvPolynomial

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `a` be a non-square in a field `k`, and let `x, w` be elements of a `k`-algebra `R` with
`x² = a w²`. Then every morphism `g : X ⟶ Spec R` over `Spec k` from a scheme `X` geometrically
integral over `k` maps `X` into the zero locus of `x` and `w`. -/
theorem range_subset_zeroLocus_of_sq_eq_algebraMap_mul_sq {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {X : Scheme.{u}} (g : X ⟶ Spec (.of R)) (sX : X ⟶ Spec (.of k))
    [GeometricallyIntegral sX] (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = sX)
    {a : k} (ha : ¬IsSquare a) {x w : R} (h : x ^ 2 = algebraMap k R a * w ^ 2) :
    Set.range g ⊆ PrimeSpectrum.zeroLocus {x, w} := by
  let : X.Over (Spec (.of k)) := ⟨sX⟩
  have : GeometricallyIntegral (X ↘ Spec (.of k)) := ‹GeometricallyIntegral sX›
  -- `φ` pulls functions on `Spec R` back to global functions on `X`.
  let φ : R →+* Γ(X, ⊤) := (g.appTop.hom).comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hφ (c : k) : φ (algebraMap k R c) = Scheme.Modules.baseRingToGlobalSections k X c := by
    have hs : (X ↘ Spec (.of k)) = g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) := hg.symm
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) c
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
    rw [Scheme.Modules.baseRingToGlobalSections_apply, hs, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, ← hnat]
    rfl
  obtain ⟨hx, hw⟩ :=
    TauCeti.AlgebraicGeometry.eq_zero_and_eq_zero_of_sq_eq_baseRingToGlobalSections_mul_sq (X := X)
      ha (u := φ x) (v := φ w) (by rw [← map_pow, h, map_mul, map_pow, hφ])
  -- A function on `Spec R` whose pullback vanishes lies in every prime in the image of `g`.
  have hmem (r : R) (hr : φ r = 0) (p : X) : r ∈ (g p).asIdeal := by
    have hr' : g.appTop ((Scheme.ΓSpecIso (.of R)).inv r) = 0 := hr
    have hp : p ∉ g ⁻¹ᵁ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) := by
      rw [Scheme.preimage_basicOpen_top, hr', Scheme.basicOpen_zero]
      exact id
    rw [basicOpen_eq_of_affine] at hp
    exact not_not.mp fun hrp ↦ hp (g.mem_preimage.mpr hrp)
  rintro _ ⟨p, rfl⟩
  exact (PrimeSpectrum.mem_zeroLocus _ _).mpr
    (Set.insert_subset_iff.mpr ⟨hmem x hx p, Set.singleton_subset_iff.mpr (hmem w hw p)⟩)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {k : Type u} [Field k]

/-- The **punctured cone** `D(x) ∪ D(w)`, the complement of the vertex, is dense in the cone
`Spec k[x, w] / (x² - a w²)`, for every `a ∈ k`. -/
theorem dense_punctured_quadraticCone (a : k) :
    Dense (SetLike.coe (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (X 0)) ⊔
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (X 1)) :
        TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial (Fin 2) k ⧸
          Ideal.span {(X 0 ^ 2 - C a * X 1 ^ 2 : MvPolynomial (Fin 2) k)})))) := by
  set I := Ideal.span {(X 0 ^ 2 - C a * X 1 ^ 2 : MvPolynomial (Fin 2) k)}
  set K := AlgebraicClosure k
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K a) two_pos
  -- The point `η` of the cone is the kernel of `x ↦ s T`, `w ↦ T`, where `s ^ 2 = a`.
  let ψ₀ : MvPolynomial (Fin 2) k →+* Polynomial K :=
    eval₂Hom ((Polynomial.C).comp (algebraMap k K)) ![Polynomial.C s * Polynomial.X, Polynomial.X]
  have hψ₀ : ∀ f ∈ I, ψ₀ f = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp [ψ₀, mul_pow, ← hs]
  let ψ := Ideal.Quotient.lift I ψ₀ hψ₀
  let η : PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ I) := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have hη : η ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (X 1)) := by
    simp [η, ψ, ψ₀, PrimeSpectrum.mem_basicOpen, Polynomial.X_ne_zero]
  -- Evaluating at `T = 0` after `ψ₀` is taking the constant coefficient.
  have heval : (Polynomial.evalRingHom 0).comp ψ₀ = (algebraMap k K).comp constantCoeff :=
    ringHom_ext (fun c ↦ by simp [ψ₀]) (fun i ↦ by fin_cases i <;> simp [ψ₀])
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro p
  by_cases hp : p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (X 0)) ⊔
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (X 1))
  · exact subset_closure hp
  rw [TopologicalSpace.Opens.mem_sup, not_or, PrimeSpectrum.mem_basicOpen,
    PrimeSpectrum.mem_basicOpen, not_not, not_not] at hp
  -- Outside the punctured cone, `p` contains `x` and `w`, hence the kernel of `ψ`.
  have hquot : (Ideal.Quotient.mk p.asIdeal).comp (Ideal.Quotient.mk I) =
      (algebraMap k _).comp constantCoeff := by
    refine ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, constantCoeff_C, ← MvPolynomial.algebraMap_eq,
        Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap]
    · fin_cases i <;> simp [Ideal.Quotient.eq_zero_iff_mem, hp.1, hp.2]
  have hle : η ≤ p := by
    intro r hr
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hc : constantCoeff f = 0 := by
      refine (algebraMap k K).injective ?_
      rw [map_zero, ← RingHom.comp_apply, ← heval, RingHom.comp_apply]
      simpa [η, ψ] using congrArg (Polynomial.eval 0) (RingHom.mem_ker.mp hr)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, hquot, RingHom.comp_apply, hc,
      map_zero]
  exact closure_mono (Set.singleton_subset_iff.mpr (Or.inr hη))
    (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes η p).mp hle))

/-- **No geometrically integral curve through the vertex meets the punctured cone.** Let `a` be a
non-square in `k`. Every `k`-morphism `g : Z ⟶ Spec k[x, w] / (x² - a w²)` from a scheme `Z`
geometrically integral over `k` maps `Z` to the vertex, so the preimage of the dense punctured cone
`D(x) ∪ D(w)` (`TauCeti.AlgebraicGeometry.dense_punctured_quadraticCone`) is empty. Since the cone
is singular at its vertex, this is why `AlgebraicGeometry.Scheme.Hom.exists_same_field_curve` asks
for a smooth neighbourhood of the rational point. -/
theorem preimage_punctured_quadraticCone_eq_bot {a : k} (ha : ¬IsSquare a) {Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (.of k)) [GeometricallyIntegral sZ]
    (g : Z ⟶ Spec (.of (MvPolynomial (Fin 2) k ⧸
      Ideal.span {(X 0 ^ 2 - C a * X 1 ^ 2 : MvPolynomial (Fin 2) k)})))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = sZ) :
    g ⁻¹ᵁ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (X 0)) ⊔
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (X 1))) = ⊥ := by
  have hrel : Ideal.Quotient.mk (Ideal.span {(X 0 ^ 2 - C a * X 1 ^ 2 : MvPolynomial (Fin 2) k)})
      (X 0) ^ 2 = algebraMap k _ a * Ideal.Quotient.mk _ (X 1) ^ 2 := by
    rw [← Ideal.Quotient.mk_algebraMap, ← map_pow, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.algebraMap_eq]
    exact Ideal.subset_span rfl
  have hrange := g.range_subset_zeroLocus_of_sq_eq_algebraMap_mul_sq sZ hg ha hrel
  refine le_bot_iff.mp fun p hp ↦ ?_
  have hzero := (PrimeSpectrum.mem_zeroLocus _ _).mp (hrange ⟨p, rfl⟩)
  obtain hp | hp := TopologicalSpace.Opens.mem_sup.mp (g.mem_preimage.mp hp)
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp hp (hzero (Set.mem_insert _ _))
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp hp (hzero (Set.mem_insert_of_mem _ rfl))

end TauCeti.AlgebraicGeometry
