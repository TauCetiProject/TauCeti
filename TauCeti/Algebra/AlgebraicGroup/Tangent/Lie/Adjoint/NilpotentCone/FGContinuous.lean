/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Exponential
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.UnipotentCone
import TauCeti.NumberTheory.Padics.FGContinuous
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# The exponential and `p`-adic families of points

Let `G = Spec H` be an affine group with finite-dimensional Lie algebra `𝔤` over a field `k` of
characteristic zero, and let `Λ` be a commutative algebra over `k` and over `ℚ_p`. Let `J` be a
compact group with a continuous homomorphism `t : J → ℤ_p`. A `Λ`-point `N` of the nilpotent cone of
`𝔤` gives the homomorphism `g ↦ exp (t g • N)` from `J` to `G(Λ)`, whose coordinates are
FG-continuous over `ℚ_p`.

This file shows a converse. Let `f : J → G(Λ)` be a homomorphism with FG-continuous coordinates that
is trivial on the kernel of `t`, and suppose that `G` is of finite type. If a point `F` of `G(Λ)`
satisfies `F * f g₀ * F⁻¹ = f g₀ ^ q` for some `q ≠ 1` and some `g₀` with `t g₀ ≠ 0`, then `f` is
`g ↦ exp (t g • N)` on an open subgroup of `J`. This is the argument of Grothendieck's `ℓ`-adic
monodromy theorem, for a group `G` in place of `GL_n` and for all coefficients `Λ`: a positive power
of `f g₀` has a logarithm, which determines `N`, and the two homomorphisms agree on a closed
subgroup of `J` that contains the kernel of `t` and a power of `g₀`. Such a subgroup is open.

## Main results

* `TauCeti.fgContinuous_nilpotentConeExp_smul_apply`: the coordinates of `exp (f s • N)` are
  FG-continuous if `f` is.
* `ContinuousMonoidHom.fgContinuous_nilpotentConeExp_toAdd_smul_apply`: the coordinates of
  `exp (t g • N)` are FG-continuous.
* `TauCeti.exists_openSubgroup_forall_eq_nilpotentConeExp_smul`: if `f` and `g ↦ exp (t g • N)`
  agree at one element which is not in the kernel of `t`, then they agree on an open subgroup.
* `TauCeti.exists_openSubgroup_forall_eq_nilpotentConeExp_smul_of_mul_eq_pow_mul`: **the monodromy
  theorem** for `f`.

## References

* J.-P. Serre, J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968), appendix.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §VIII.2.
-/

public section

open TensorProduct WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type*} [CommRing Λ] [Algebra k Λ] {p : ℕ} [Fact p.Prime]
  [Algebra ℚ_[p] Λ] {J : Type*} [Group J] [TopologicalSpace J] [CompactSpace J]
  {t : J →ₜ* Multiplicative ℤ_[p]} {f : J →* WithConv (H →ₐ[k] Λ)}

section Line

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}

/-- **The exponential of an FG-continuous family on a line of the nilpotent cone** has FG-continuous
coordinates, because these are polynomials in the scalar. -/
theorem fgContinuous_nilpotentConeExp_smul_apply {R S : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [TopologicalSpace S] [Algebra R Λ] (hN : N ∈ nilpotentConePoints k H Λ)
    {f : S → Λ} (hf : FGContinuous R f) (h : H) :
    FGContinuous R fun s ↦
      (nilpotentConeExp (f s • N) (smul_mem_nilpotentConePoints _ hN)).ofConv h := by
  obtain ⟨p, hp⟩ := exists_polynomial_nilpotentConeExp_smul_apply_eq_eval hN h
  simpa only [hp] using hf.polynomial_eval p

omit [CompactSpace J] in
variable (t) in
/-- The homomorphism `g ↦ exp (t g • N)` has FG-continuous coordinates, for a continuous
homomorphism `t : J → ℤ_p` and a point `N` of the nilpotent cone. -/
theorem _root_.ContinuousMonoidHom.fgContinuous_nilpotentConeExp_toAdd_smul_apply
    (hN : N ∈ nilpotentConePoints k H Λ) (h : H) :
    FGContinuous ℚ_[p] fun g ↦ (nilpotentConeExp (algebraMap ℚ_[p] Λ (t g).toAdd • N)
      (smul_mem_nilpotentConePoints _ hN)).ofConv h :=
  fgContinuous_nilpotentConeExp_smul_apply hN
    (.of_continuous (continuous_subtypeVal.comp (continuous_toAdd.comp t.continuous))
      (Algebra.linearMap ℚ_[p] Λ)) h

/-- Let `t : J → ℤ_p` be a continuous homomorphism on a compact group, and let `f : J → G(Λ)` be a
homomorphism with FG-continuous coordinates that is trivial on the kernel of `t`. If
`f g₀ = exp (t g₀ • N)` for one element `g₀` with `t g₀ ≠ 0`, then `f g = exp (t g • N)` for all `g`
in an open subgroup. -/
theorem exists_openSubgroup_forall_eq_nilpotentConeExp_smul
    (hf : ∀ h, FGContinuous ℚ_[p] fun g ↦ (f g).ofConv h) (hker : t.ker ≤ f.ker)
    (hN : N ∈ nilpotentConePoints k H Λ) {g₀ : J} (hg₀ : t g₀ ≠ 1)
    (h : f g₀ = nilpotentConeExp (algebraMap ℚ_[p] Λ (t g₀).toAdd • N)
      (smul_mem_nilpotentConePoints _ hN)) :
    ∃ U : OpenSubgroup J, ∀ g ∈ U, f g = nilpotentConeExp (algebraMap ℚ_[p] Λ (t g).toAdd • N)
      (smul_mem_nilpotentConePoints _ hN) := by
  let : Algebra ℤ_[p] Λ := Algebra.compHom Λ (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] Λ := .of_algebraMap_eq fun _ ↦ rfl
  let e : J →* WithConv (H →ₐ[k] Λ) :=
    { toFun g := nilpotentConeExp (algebraMap ℚ_[p] Λ (t g).toAdd • N)
        (smul_mem_nilpotentConePoints _ hN)
      map_one' := by simp
      map_mul' g g' := by
        simp only [map_mul, toAdd_mul, PadicInt.coe_add, map_add, nilpotentConeExp_add_smul hN] }
  -- An element `g` is in `f.eqLocus e` if `f g = e g`, by definition.
  refine ⟨⟨f.eqLocus e, t.isOpen_of_isClosed_of_ker_le_padicInt
    (?_ : IsClosed {g | f g = e g}) (fun g hg ↦ ?_) h hg₀⟩, fun g hg ↦ hg⟩
  · -- Pass to the compact ring `ℤ_p`, over which FG-continuous functions agree on a closed set.
    exact isClosed_setOf_eq_of_fgContinuousOnCompacts_apply (R := ℤ_[p])
      (fun h ↦ (fgContinuous_padicInt_iff_padic.2 (hf h)).fgContinuousOnCompacts)
      fun h ↦ (fgContinuous_padicInt_iff_padic.2
        (t.fgContinuous_nilpotentConeExp_toAdd_smul_apply hN h)).fgContinuousOnCompacts
  · have htg : t g = 1 := MonoidHom.mem_ker.1 hg
    exact (MonoidHom.mem_ker.1 (hker hg)).trans (by simp [e, htg])

end Line

/-- **The monodromy theorem for homomorphisms to an affine group.** Let `t : J → ℤ_p` be a
continuous homomorphism on a compact group, and let `f : J → G(Λ)` be a homomorphism with
FG-continuous coordinates that is trivial on the kernel of `t`, for an affine group `G` of finite
type over `k`. Let `F * f g₀ * F⁻¹ = f g₀ ^ q` with `q ≠ 1`, for a point `F` of `G(Λ)` and an
element `g₀` with `t g₀ ≠ 0`. Then there is a `Λ`-point `N` of the nilpotent cone such that
`f g = exp (t g • N)` for all `g` in an open subgroup. -/
theorem exists_openSubgroup_forall_eq_nilpotentConeExp_smul_of_mul_eq_pow_mul
    [Algebra.FiniteType k H] (hf : ∀ h, FGContinuous ℚ_[p] fun g ↦ (f g).ofConv h)
    (hker : t.ker ≤ f.ker) {g₀ : J} (hg₀ : t g₀ ≠ 1) {F : WithConv (H →ₐ[k] Λ)} {q : ℕ}
    (hq : q ≠ 1) (hF : F * f g₀ = f g₀ ^ q * F) :
    ∃ (N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H))
      (hN : N ∈ nilpotentConePoints k H Λ) (U : OpenSubgroup J), ∀ g ∈ U,
        f g = nilpotentConeExp (algebraMap ℚ_[p] Λ (t g).toAdd • N)
          (smul_mem_nilpotentConePoints _ hN) := by
  obtain ⟨m, hm, z, hz, hzm⟩ := exists_nilpotentConeExp_eq_pow hq hF
  have htm : t (g₀ ^ m) ≠ 1 := by simpa [hm] using hg₀
  have hu : IsUnit (algebraMap ℚ_[p] Λ (t (g₀ ^ m)).toAdd) :=
    (IsUnit.mk0 _ (PadicInt.coe_ne_zero.2 fun h ↦ htm (Multiplicative.toAdd.injective h))).map _
  -- `N` is the logarithm of `f g₀ ^ m`, divided by `t (g₀ ^ m)`.
  obtain ⟨N, hN, rfl⟩ : ∃ N ∈ nilpotentConePoints k H Λ,
      algebraMap ℚ_[p] Λ (t (g₀ ^ m)).toAdd • N = z :=
    ⟨(↑hu.unit⁻¹ : Λ) • z, smul_mem_nilpotentConePoints _ hz, by simp [smul_smul]⟩
  exact ⟨N, hN, exists_openSubgroup_forall_eq_nilpotentConeExp_smul hf hker hN htm
    ((map_pow f g₀ m).trans hzm.symm)⟩

end TauCeti
