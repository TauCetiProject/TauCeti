/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.Differential
public import TauCeti.AlgebraicGeometry.TangentSpace.TangentCone.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal.Point
import TauCeti.RingTheory.MvPolynomial.LocalOrder

/-!
# Equations of the tangent cone of an affine scheme

Let `A` be an algebra over a field `k`, and let `ρ : A →ₐ[k] k` be a `k`-rational point of
`Spec A`. The `k`-points of the tangent cone of `Spec A` at `ρ` are described by equations. If `A`
is a quotient of a polynomial ring, these are the initial forms at `ρ` of all elements of the ideal
of relations. For a hypersurface the initial form of its equation suffices.

There is no finiteness assumption on `A` or on the set of variables.

## Main declarations

* `TauCeti.AlgebraicGeometry.mem_tangentConePoints_kernelPoint_iff_forall_isHomogeneous`: the
  equations of the tangent cone in terms of the powers of the ideal `ker ρ`.
* `TauCeti.AlgebraicGeometry.mem_tangentConePoints_kernelPoint_iff_forall_orderAt`: the points of
  the tangent cone are the common zeros of the initial forms of the equations of `Spec A`.
* `TauCeti.AlgebraicGeometry.mem_tangentConePoints_kernelPoint_iff_of_ker_eq_span_singleton`: the
  case of a hypersurface.
-/

public section

open AlgebraicGeometry IsLocalRing MvPolynomial

universe u

namespace TauCeti.AlgebraicGeometry

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ρ : A →ₐ[k] k}
  {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of A)) ρ.kernelPoint)} {σ : Type*}

/-- The points of the tangent cone of `Spec A` at a rational point `ρ`, in terms of the powers of
the ideal `ker ρ`. If the functions `aᵢ` generate `ker ρ`, a tangent vector `v` is a point of the
tangent cone exactly when its coordinates `v (d aᵢ)` are a zero of each homogeneous polynomial `P`
over `k`, of some degree `n`, such that `P(a) ∈ (ker ρ) ^ (n + 1)`. -/
theorem mem_tangentConePoints_kernelPoint_iff_forall_isHomogeneous {a : σ → A}
    (hspan : Ideal.span (Set.range a) = RingHom.ker (ρ : A →+* k)) :
    v ∈ tangentConePoints k (Spec (.of A)) ρ.kernelPoint ↔
      ∀ (n : ℕ) (P : MvPolynomial σ k), P.IsHomogeneous n →
        aeval a P ∈ RingHom.ker (ρ : A →+* k) ^ (n + 1) →
          eval (fun i ↦ v (ρ.kernelPointDifferential (a i))) P = 0 := by
  have ha (i) : ρ (a i) = 0 :=
    RingHom.mem_ker.mp (hspan ▸ Ideal.subset_span (Set.mem_range_self i) :
      a i ∈ RingHom.ker (ρ : A →+* k))
  let g := StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint
  have hg (i) : g (a i) ∈ maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) :=
    (ρ.toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff _).mpr (ha i)
  have hd (i) : ρ.kernelPointDifferential (a i) = Ideal.toCotangent _ ⟨g (a i), hg i⟩ := by
    rw [ρ.kernelPointDifferential_apply]
    simp only [ha, map_zero, sub_zero, g]
  have hstalk (b : A) : algebraMap A ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) b = g b := by
    rw [StructureSheaf.coe_toStalkAlgHom]
    exact StructureSheaf.algebraMap_stalk_Spec_apply (.of A) _ b
  have hmem (n : ℕ) (b : A) :
      g b ∈ maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) ^ n ↔
        b ∈ RingHom.ker (ρ : A →+* k) ^ n := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow (RingHom.ker (ρ : A →+* k))
      ((Spec (.of A)).presheaf.stalk ρ.kernelPoint), Ideal.under_def, Ideal.mem_comap, hstalk]
  have hle : maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) ≤
      Ideal.span (Set.range fun i ↦ g (a i)) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker (ρ : A →+* k)), ← hspan,
      Ideal.map_span, ← Set.range_comp]
    exact (congrArg Ideal.span (congrArg Set.range (funext fun i ↦ hstalk (a i)))).le
  rw [IsLocalRing.mem_tangentConePoints_iff_forall_isHomogeneous hg
    (bijective_algebraMap_of_linearEquiv ρ.kernelResidueFieldAlgEquiv.toLinearEquiv).surjective hle]
  simp only [hd]
  refine forall₂_congr fun n P ↦ forall_congr' fun hP ↦ ?_
  rw [← hmem, ← AlgHom.comp_apply, comp_aeval]

/-- For a surjection `π` from a polynomial ring onto `A`, the ideal of the rational point `ρ` is the
image of the ideal of the point of affine space with coordinates `ρ (π Xᵢ)`. -/
private theorem map_vanishingIdeal_singleton_eq_ker {π : MvPolynomial σ k →ₐ[k] A}
    (hπ : Function.Surjective π) :
    (vanishingIdeal k {fun i ↦ ρ (π (X i))}).map (π : MvPolynomial σ k →+* A) =
      RingHom.ker (ρ : A →+* k) := by
  have h : (ρ : A →+* k).comp (π : MvPolynomial σ k →+* A) = eval fun i ↦ ρ (π (X i)) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [← MvPolynomial.algebraMap_eq]) fun i ↦ by simp
  rw [vanishingIdeal_singleton_eq_ker_eval, ← h, ← RingHom.comap_ker,
    Ideal.map_comap_of_surjective (π : MvPolynomial σ k →+* A) hπ]

/-- **The points of the tangent cone are the common zeros of the initial forms.** Let `A` be a
quotient `π` of the polynomial ring in variables `Xᵢ`, and let `c` be the point of affine space with
coordinates `ρ (π Xᵢ)`. A tangent vector `v` of `Spec A` at `ρ` is a point of the tangent cone
exactly when, for every equation `f ∈ ker π` of order at least `n` at `c`, the degree-`n` part of
the expansion of `f` at `c` vanishes at the coordinates `v (d (π Xᵢ))`.

If `f` has order exactly `n`, this part is the initial form of `f` at `c`; if the order is larger,
it is zero. -/
theorem mem_tangentConePoints_kernelPoint_iff_forall_orderAt {π : MvPolynomial σ k →ₐ[k] A}
    (hπ : Function.Surjective π) :
    v ∈ tangentConePoints k (Spec (.of A)) ρ.kernelPoint ↔
      ∀ f ∈ RingHom.ker (π : MvPolynomial σ k →+* A), ∀ n : ℕ,
        n ≤ f.orderAt (fun i ↦ ρ (π (X i))) →
          eval (fun i ↦ v (ρ.kernelPointDifferential (π (X i))))
            (homogeneousComponent n (taylor (fun i ↦ ρ (π (X i))) f)) = 0 := by
  have hker := map_vanishingIdeal_singleton_eq_ker (ρ := ρ) hπ
  set c : σ → k := fun i ↦ ρ (π (X i))
  -- `ker ρ` is generated by the functions `π (Xᵢ - cᵢ)`, whose differentials are those of `π Xᵢ`.
  have hspan : Ideal.span (Set.range fun i ↦ π (X i - C (c i))) = RingHom.ker (ρ : A →+* k) := by
    simp only [← hker, vanishingIdeal_singleton_eq_ker_eval, ker_eval, Ideal.map_span,
      ← Set.range_comp, Function.comp_def, RingHom.coe_coe]
  have hd (i) : ρ.kernelPointDifferential (π (X i - C (c i))) =
      ρ.kernelPointDifferential (π (X i)) := by
    rw [← MvPolynomial.algebraMap_eq, map_sub, map_sub, AlgHom.commutes,
      ρ.kernelPointDifferential_algebraMap, sub_zero]
  have haeval (P : MvPolynomial σ k) :
      aeval (fun i ↦ π (X i - C (c i))) P = π (taylor (-c) P) := by
    rw [← AlgHom.comp_apply]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [sub_eq_add_neg]) P
  rw [mem_tangentConePoints_kernelPoint_iff_forall_isHomogeneous hspan]
  simp only [hd, haeval, ← hker, ← Ideal.map_pow]
  refine ⟨fun H f hf n hn ↦ H n _ (homogeneousComponent_isHomogeneous n _) ?_,
    fun H n P hP hmem ↦ ?_⟩
  · have h := Ideal.mem_map_of_mem (π : MvPolynomial σ k →+* A)
      (taylor_neg_homogeneousComponent_taylor_sub_mem_pow hn)
    rwa [map_sub, RingHom.mem_ker.mp hf, sub_zero] at h
  · -- Correct `P(X - c)` by some `q` of order at least `n + 1` to an equation of initial form `P`.
    obtain ⟨q, hq, hqP⟩ :=
      (Ideal.mem_map_iff_of_surjective (π : MvPolynomial σ k →+* A) hπ).mp hmem
    have hf : taylor (-c) P - q ∈ RingHom.ker (π : MvPolynomial σ k →+* A) := by
      rw [RingHom.mem_ker, map_sub, hqP, RingHom.coe_coe, sub_self]
    have h := H _ hf n <| (mem_pow_vanishingIdeal_singleton_iff ..).mp <|
      sub_mem (hP.taylor_neg_mem_pow_vanishingIdeal_singleton c)
        (Ideal.pow_le_pow_right n.le_succ hq)
    rwa [map_sub, taylor_taylor, add_neg_cancel, taylor_zero, map_sub,
      (succ_le_orderAt_iff_homogeneousComponent_eq_zero.mp
        ((mem_pow_vanishingIdeal_singleton_iff ..).mp hq)).2, sub_zero,
      homogeneousComponent_eq_self hP] at h

/-- **The points of the tangent cone of a hypersurface are the zeros of its initial form.** Let `A`
be presented as the quotient of a polynomial ring by one equation `f`, of order `n` at the point `c`
of affine space with coordinates `ρ (π Xᵢ)`. A tangent vector `v` of `Spec A` at `ρ` is a point of
the tangent cone exactly when the degree-`n` part of the expansion of `f` at `c` vanishes at the
coordinates `v (d (π Xᵢ))`. -/
theorem mem_tangentConePoints_kernelPoint_iff_of_ker_eq_span_singleton
    {π : MvPolynomial σ k →ₐ[k] A} (hπ : Function.Surjective π) {f : MvPolynomial σ k}
    (hf : RingHom.ker (π : MvPolynomial σ k →+* A) = Ideal.span {f}) {n : ℕ}
    (hn : f.orderAt (fun i ↦ ρ (π (X i))) = n) :
    v ∈ tangentConePoints k (Spec (.of A)) ρ.kernelPoint ↔
      eval (fun i ↦ v (ρ.kernelPointDifferential (π (X i))))
        (homogeneousComponent n (taylor (fun i ↦ ρ (π (X i))) f)) = 0 := by
  rw [mem_tangentConePoints_kernelPoint_iff_forall_orderAt hπ, hf]
  refine ⟨fun H ↦ H f (Ideal.mem_span_singleton_self f) n hn.ge, fun h g hg N hN ↦ ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hg
  rcases hN.lt_or_eq with hlt | heq
  · rw [(succ_le_orderAt_iff_homogeneousComponent_eq_zero.mp
      (by exact_mod_cast Order.add_one_le_of_lt hlt)).2, map_zero]
  · rw [orderAt_mul, hn] at heq
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℕ∞) = g.orderAt fun i ↦ ρ (π (X i)) :=
      ENat.ne_top_iff_exists.mp fun htop ↦ by simp [htop] at heq
    rw [← hm] at heq
    obtain rfl : N = n + m := by exact_mod_cast heq
    rw [map_mul, homogeneousComponent_mul_of_le_order (orderAt_def f _ ▸ hn.ge)
      (orderAt_def g _ ▸ hm.le), map_mul, h, zero_mul]

end TauCeti.AlgebraicGeometry
