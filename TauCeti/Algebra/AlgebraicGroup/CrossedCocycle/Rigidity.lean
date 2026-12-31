/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Reduction
import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Orbit
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Rigidity of homomorphisms from a finite group

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, and let
`Γ` be a finite group whose order is invertible in `k`. A homomorphism from `Γ` to `G(R)`, for a
`k`-algebra `R`, is a family of homomorphisms `Γ → G` with base `Spec R`. If `Spec R` is connected,
then any two members of the family, at points of `Spec R` with values in an algebraically closed
field, are conjugate.

For smooth `G`, a homomorphism is a crossed cocycle for the trivial action, and a family of crossed
cocycles with a connected base stays in one orbit. In general, the reduction of `G` is smooth, as
`k` is perfect, and the family over the reduction of `R` takes values in it.

## Main results

* `TauCeti.HopfAlgebra.exists_forall_mul_mapValue_mul_inv_eq`: the members of a family of
  homomorphisms from `Γ` to `G` with a connected base are conjugate.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2 and §3.
-/

public section

namespace TauCeti.HopfAlgebra

open TauCeti.CommHopfAlgCat WithConv

universe u

/-- The case of a smooth group of `exists_forall_mul_mapValue_mul_inv_eq`. -/
private theorem exists_forall_mul_mapValue_mul_inv_eq_of_smooth {k H R K : Type u} [Field k]
    [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.Smooth k H] [CommRing R]
    [Algebra k R] [ConnectedSpace (PrimeSpectrum R)] [Field K] [IsAlgClosed K] [Algebra k K]
    {Γ : Type*} [Group Γ] (hΓ : (Nat.card Γ : k) ≠ 0) (φ : Γ →* WithConv (H →ₐ[k] R))
    (s t : R →ₐ[k] K) : ∃ g : WithConv (H →ₐ[k] K),
      ∀ γ, g * AlgHom.mapValue s (φ γ) * g⁻¹ = AlgHom.mapValue t (φ γ) := by
  let c : CrossedCocycle (pointsAction (1 : Γ →* CategoryTheory.Aut (.of k H)) R) :=
    ⟨φ, fun γ δ ↦ by simp⟩
  obtain ⟨c₀, hc₀⟩ := CrossedCocycle.exists_forall_exists_smul_mapCocycle_eq_map hΓ c
  obtain ⟨g, hg⟩ := hc₀ s
  obtain ⟨g', hg'⟩ := hc₀ t
  refine ⟨g' * g⁻¹, fun γ ↦ ?_⟩
  have h : (g' * g⁻¹) • c.map (AlgHom.mapValue s) (mapValue_pointsAction 1 s) =
      c.map (AlgHom.mapValue t) (mapValue_pointsAction 1 t) := by
    rw [mul_smul, ← hg, inv_smul_smul, hg']
  simpa [c] using DFunLike.congr_fun h γ

/-- **Rigidity of homomorphisms from a finite group.** Let `G = Spec H` be an affine group of finite
type over an algebraically closed field `k`, and let `Γ` be a finite group whose order is invertible
in `k`. Let the spectrum of `R` be connected, and let `φ : Γ →* G(R)` be a homomorphism. Then the
images of `φ` in `G(K)` at two points `s` and `t` of `Spec R` with values in an algebraically closed
field `K` are conjugate. -/
theorem exists_forall_mul_mapValue_mul_inv_eq {k H R K : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing R] [Algebra k R]
    [ConnectedSpace (PrimeSpectrum R)] [Field K] [IsAlgClosed K] [Algebra k K] {Γ : Type*} [Group Γ]
    (hΓ : (Nat.card Γ : k) ≠ 0) (φ : Γ →* WithConv (H →ₐ[k] R)) (s t : R →ₐ[k] K) :
    ∃ g : WithConv (H →ₐ[k] K),
      ∀ γ, g * AlgHom.mapValue s (φ γ) * g⁻¹ = AlgHom.mapValue t (φ γ) := by
  -- The reduction `G_red` of `G` is smooth, and the homomorphism to `G(R_red)` lifts to `G_red`.
  let H' := _root_.CommHopfAlgCat.of k H
  let I := HopfIdeal.reduction k H
  let N := nilradical R
  have : Algebra.Smooth k (H ⧸ I.toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp <| smoothCommHopfAlgProperty_of_perfectField_of_isReduced
      k (_root_.CommHopfAlgCat.of k (H ⧸ I.toIdeal))
  have : IsReduced (R ⧸ N) := inferInstance
  have : ConnectedSpace (PrimeSpectrum (R ⧸ N)) :=
    (PrimeSpectrum.isHomeomorph_comap (Ideal.Quotient.mk N)
      (fun x ↦ ⟨1, one_pos, by simpa [RingHom.mem_range] using Ideal.Quotient.mk_surjective x⟩)
      (by simp [N])).homeomorph.connectedSpace_iff.mpr ‹_›
  let q : H →ₐc[k] H ⧸ I.toIdeal := (CommHopfAlgCat.mkQuotient H' I).hom
  let φ₀ : Γ →* WithConv (H ⧸ I.toIdeal →ₐ[k] R ⧸ N) :=
    (H'.reductionPointsMulEquiv (R ⧸ N)).symm.toMonoidHom.comp
      ((AlgHom.mapValue (Ideal.Quotient.mkₐ k N)).comp φ)
  have hφ₀ (γ : Γ) : BialgHom.mapDomain q (φ₀ γ) =
      AlgHom.mapValue (Ideal.Quotient.mkₐ k N) (φ γ) :=
    (congrFun (coe_quotientPointsHom H' I (.of k (R ⧸ N))) (φ₀ γ)).symm.trans
      (H'.quotientPointsHom_reductionPointsMulEquiv_symm_apply (R ⧸ N) _)
  let r (s : R →ₐ[k] K) : R ⧸ N →ₐ[k] K := Ideal.Quotient.liftₐ N s fun a ha ↦
    ((mem_nilradical.mp ha).map s).eq_zero
  have hr (s : R →ₐ[k] K) (γ : Γ) :
      BialgHom.mapDomain q (AlgHom.mapValue (r s) (φ₀ γ)) = AlgHom.mapValue s (φ γ) := by
    rw [BialgHom.mapDomain_mapValue_apply, hφ₀, AlgHom.mapValue_mapValue,
      Ideal.Quotient.liftₐ_comp]
  obtain ⟨g, hg⟩ := exists_forall_mul_mapValue_mul_inv_eq_of_smooth hΓ φ₀ (r s) (r t)
  refine ⟨BialgHom.mapDomain q g, fun γ ↦ ?_⟩
  rw [← hr s, ← hr t, ← hg, map_mul, map_mul, map_inv]

end TauCeti.HopfAlgebra
