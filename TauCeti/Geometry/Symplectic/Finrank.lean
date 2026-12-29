/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.LinearAlgebra.Complex.Finrank
public import TauCeti.LinearAlgebra.Eigenspace.Anticommute
public import TauCeti.LinearAlgebra.TotallyReal.Finrank
import TauCeti.Algebra.Order.Ring.Square
import TauCeti.Geometry.Symplectic.Complex.Module.Hom
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# An almost complex structure forces even real dimension

A pointwise almost complex structure `J` on a real module `V` turns `V` into a complex vector
space (`TauCeti.AlmostComplexStructure.complexModule`), where multiplication by `i` is `J`. Since
`ℂ` is a degree-two extension of `ℝ`, the tower law forces the real dimension of `V` to be twice
its complex dimension, hence even. This is the classical fact that a manifold (or vector bundle)
admitting an almost complex structure is even-dimensional (McDuff--Salamon, *J-holomorphic Curves
and Symplectic Topology*, Section 2.1), recorded here at the pointwise linear-algebra level.

The tower-law identities are stated without a finite-dimensionality hypothesis:
`Module.finrank_mul_finrank` holds for `Module.finrank` unconditionally (an infinite-dimensional
`V` has `Module.finrank ℝ V = 0 = 2 * 0`), so the identities below need no `FiniteDimensional`
assumption.

## Main declarations

* `TauCeti.AlmostComplexStructure.complexFinrank`: the `ℂ`-dimension of `V` under the complex
  module structure induced by `J`.
* `TauCeti.AlmostComplexStructure.complexFinrank_def`: `complexFinrank` is `Module.finrank ℂ V`
  under the induced complex structure.
* `TauCeti.AlmostComplexStructure.finrank_real_eq_two_mul_complexFinrank`: the real dimension is
  twice the complex dimension, `finrank ℝ V = 2 * J.complexFinrank`.
* `TauCeti.AlmostComplexStructure.exists_linearEquiv_I_smul`: an almost complex structure on a
  finite-dimensional real module is the transport of multiplication by `i` from any complex vector
  space of half the dimension.
* `TauCeti.AlmostComplexStructure.exists_conjugation`: a complex structure on a
  finite-dimensional real space admits a real-linear involution anticommuting with it.
* `TauCeti.AlmostComplexStructure.even_finrank_real`: the real dimension of a module carrying an
  almost complex structure is even.
* `TauCeti.AlmostComplexStructure.finrank_eq_two_mul_finrank_fin_fun`: the real dimension is twice
  the complex dimension of `ℂᵐ` for `m = finrank ℝ V / 2`.
* `TauCeti.AlmostComplexStructure.even_finrank_of_forall_mem`: a `J`-invariant subspace has even
  real dimension.
* `TauCeti.AlmostComplexStructure.not_isCompl_iff_le`: a `J`-invariant subspace of real codimension
  two and a `J`-invariant subspace of dimension at most two are complementary unless the first
  contains the second.
* `TauCeti.AlmostComplexStructure.comp_ne_zero_iff_isCompl_range`: in real dimension four, a normal
  coordinate of a complex line detects whether a second complex line is complementary to it.
* `TauCeti.AlmostComplexStructure.even_finrank_genEigenspace_zero_of_anticommute`: the generalized
  `0`-eigenspaces of an endomorphism anticommuting with `J` have even real dimension.
* `TauCeti.AlmostComplexStructure.isEmpty_of_odd_finrank`: an odd-dimensional real module admits no
  almost complex structure.
* `TauCeti.AlmostComplexStructure.span_pair_eq_top_of_finrank_eq_two` and
  `TauCeti.AlmostComplexStructure.span_pair_eq_top_of_finrank_le_two`: in real dimension two, every
  nonzero vector `v` and its image `J v` span the module.
* `TauCeti.AlmostComplexStructure.bilin_eq_zero_of_finrank_le_two` and
  `TauCeti.AlmostComplexStructure.bilin_eq_zero_of_finrank_eq_two`: in real dimension at most two, a
  bilinear map vanishing on every `(v, v)` and `(v, J v)` is zero.
* `TauCeti.AlmostComplexStructure.bilin_apply_apply_eq_of_finrank_le_two`: in real dimension at
  most two, `J` preserves every alternating bilinear map.
* `TauCeti.AlmostComplexStructure.finrank_eq_complexFinrank_of_isMaximalTotallyReal`: a maximal
  totally real subspace has real dimension equal to the complex dimension of the ambient space.
  This is the statement that the totally real tori `T_α`, `T_β` in the symmetric product
  `Sym^g(Σ)` of a Heegaard surface are `g`-dimensional.

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.1.
-/

public section

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace AlmostComplexStructure

/-- The complex dimension of `V` with respect to an almost complex structure `J`: the
`ℂ`-dimension of `V` under the complex module structure induced by `J`
(`AlmostComplexStructure.complexModule`). -/
@[expose] noncomputable def complexFinrank (J : AlmostComplexStructure V) : ℕ :=
  letI := J.complexModule
  Module.finrank ℂ V

/-- The complex dimension of `J` is the `ℂ`-dimension of `V` under the induced complex structure. -/
@[simp]
lemma complexFinrank_def (J : AlmostComplexStructure V) :
    letI := J.complexModule
    J.complexFinrank = Module.finrank ℂ V :=
  rfl

/-- The real dimension of a module carrying an almost complex structure `J` is twice its complex
dimension: `finrank ℝ V = 2 * J.complexFinrank`. This is the tower law `finrank ℝ V =
finrank ℝ ℂ * finrank ℂ V` together with `finrank ℝ ℂ = 2`. -/
theorem finrank_real_eq_two_mul_complexFinrank (J : AlmostComplexStructure V) :
    Module.finrank ℝ V = 2 * J.complexFinrank := by
  let := J.complexModule
  let := J.complexModule_isScalarTower
  rw [J.complexFinrank_def]
  exact finrank_real_eq_two_mul_finrank_complex

/-- If `finrank ℝ V = 2 * finrank ℂ G` for a finite-dimensional complex vector space `G`, the
almost complex structure `J` is the transport of multiplication by `i` on `G` by a real linear
isomorphism: `(V, J)` and `G` are isomorphic complex vector spaces. -/
theorem exists_linearEquiv_I_smul [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
    [FiniteDimensional ℂ G] (hG : Module.finrank ℝ V = 2 * Module.finrank ℂ G) :
    ∃ φ : G ≃ₗ[ℝ] V, ∀ z, φ (Complex.I • z) = J (φ z) := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hrank : Module.finrank ℂ G = Module.finrank ℂ V := by
    have := J.finrank_real_eq_two_mul_complexFinrank
    rw [J.complexFinrank_def] at this
    omega
  let ψ : G ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq G V hrank
  exact ⟨ψ.restrictScalars ℝ, fun z ↦ by
    simpa only [LinearEquiv.restrictScalars_apply, map_smul] using J.complexModule_I_smul (ψ z)⟩

/-- **Conjugations exist.** A complex structure `J` on a finite-dimensional real vector space
admits a *conjugation*: a real-linear involution `K` that anticommutes with `J`, such as
coordinatewise complex conjugation under an identification of `(V, J)` with `ℂⁿ`. -/
theorem exists_conjugation [FiniteDimensional ℝ V] (J : AlmostComplexStructure V) :
    ∃ K : V ≃ₗ[ℝ] V, (∀ v, K (K v) = v) ∧ ∀ v, K (J v) = -J (K v) := by
  obtain ⟨φ, hφ⟩ := J.exists_linearEquiv_I_smul (G := Fin J.complexFinrank → ℂ) (by
    rw [Module.finrank_fin_fun, J.finrank_real_eq_two_mul_complexFinrank])
  let c : (Fin J.complexFinrank → ℂ) →ₗ[ℝ] (Fin J.complexFinrank → ℂ) :=
    { toFun := fun z i ↦ star (z i)
      map_add' := fun z w ↦ funext fun i ↦ star_add (z i) (w i)
      map_smul' := fun r z ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, star_smul, star_trivial, RingHom.id_apply] }
  have hc : Function.Involutive c := fun z ↦ by
    ext i
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def, Complex.conj_conj]
  have hcI (z : Fin J.complexFinrank → ℂ) : c (Complex.I • z) = -(Complex.I • c z) := by
    ext i
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Complex.star_def, map_mul, Complex.conj_I]
    ring
  refine ⟨φ.symm.trans ((LinearEquiv.ofInvolutive c hc).trans φ), fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.coe_ofInvolutive, hc (φ.symm v), LinearEquiv.apply_symm_apply]
  obtain ⟨z, rfl⟩ := φ.surjective v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← hφ,
    LinearEquiv.coe_ofInvolutive, hcI, map_neg]

/-- The real dimension of a module carrying an almost complex structure is even
(`Module.End.even_finrank_of_mul_self_eq_neg_one`, since `-1` is not a square in `ℝ`). -/
theorem even_finrank_real (J : AlmostComplexStructure V) :
    Even (Module.finrank ℝ V) :=
  Module.End.even_finrank_of_mul_self_eq_neg_one not_isSquare_neg_one
    (by simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using J.square_neg)

/-- The real dimension of a real module `V` carrying an almost complex structure is twice the
complex dimension of `ℂᵐ`, where `m = finrank ℝ V / 2`; that is, `V` and `ℂᵐ` have the same real
dimension. So `ℂᵐ` is a complex model of a finite-dimensional `V`. -/
theorem finrank_eq_two_mul_finrank_fin_fun (J : AlmostComplexStructure V) :
    Module.finrank ℝ V = 2 * Module.finrank ℂ (Fin (Module.finrank ℝ V / 2) → ℂ) := by
  rw [Module.finrank_fin_fun, Nat.two_mul_div_two_of_even J.even_finrank_real]

/-- A real subspace invariant under an almost complex structure has even real dimension: `J`
restricts to an almost complex structure on it. -/
theorem even_finrank_of_forall_mem (J : AlmostComplexStructure V) {p : Submodule ℝ V}
    (hp : ∀ v ∈ p, J v ∈ p) : Even (Module.finrank ℝ p) :=
  even_finrank_real
    { toLinearMap := J.toLinearMap.restrict hp
      square_neg := by ext v; simp }

/-- **A complex hyperplane and a complex line are complementary unless the line lies in the
hyperplane.** Let `P` and `Q` be real subspaces of a real vector space, invariant under an almost
complex structure `J`, with `P` of real codimension two and `Q` of dimension at most two: a complex
hyperplane and a complex line, except that `Q` may be zero. They are not complementary if and only
if `Q` lies in `P`. -/
theorem not_isCompl_iff_le (J : AlmostComplexStructure V) {P Q : Submodule ℝ V}
    (hP : ∀ v ∈ P, J v ∈ P) (hQ : ∀ v ∈ Q, J v ∈ Q)
    (hPV : Module.finrank ℝ P + 2 = Module.finrank ℝ V) (hQ2 : Module.finrank ℝ Q ≤ 2) :
    ¬ IsCompl P Q ↔ Q ≤ P := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have hPQ : ∀ v ∈ P ⊓ Q, J v ∈ P ⊓ Q := fun v hv ↦ ⟨hP v hv.1, hQ v hv.2⟩
  obtain ⟨q, hq⟩ := J.even_finrank_of_forall_mem hQ
  obtain ⟨r, hr⟩ := J.even_finrank_of_forall_mem hPQ
  constructor
  · -- `P ⊓ Q` is `J`-invariant, so it is zero or all of `Q`.
    intro h
    by_cases hd : Disjoint P Q
    · have hQ0 : Module.finrank ℝ Q = 0 := by
        by_contra hne
        exact h ((Submodule.isCompl_iff_disjoint P Q (by omega)).2 hd)
      rw [Submodule.finrank_eq_zero.1 hQ0]
      exact bot_le
    · have hne : Module.finrank ℝ ↥(P ⊓ Q) ≠ 0 := fun h0 ↦
        hd (disjoint_iff.2 (Submodule.finrank_eq_zero.1 h0))
      exact inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (by omega))
  · intro hle h
    have h4 := Submodule.finrank_add_eq_of_isCompl h
    have := Submodule.finrank_mono hle
    have hQ0 : Q = ⊥ := (inf_eq_right.2 hle).symm.trans h.inf_eq_bot
    rw [hQ0, finrank_bot] at h4
    omega

/-- **A normal coordinate of a complex line detects transversality to it.** Let `J` be an almost
complex structure on a real four-dimensional space `V`, let `A ≠ 0` and `B` be complex-linear maps
from `ℂ` to `(V, J)`, and let `L` be a real-linear map from `V` onto `ℂ` which vanishes on the range
of `A`. Then `L ∘ B ≠ 0` if and only if the ranges of `A` and `B` are complementary. -/
theorem comp_ne_zero_iff_isCompl_range (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 4) {A B : ℂ →ₗ[ℝ] V}
    (hA : IsComplexLinearMap (ofComplexModule ℂ) J A)
    (hB : IsComplexLinearMap (ofComplexModule ℂ) J B) (hA0 : A ≠ 0) {L : V →ₗ[ℝ] ℂ}
    (hL : Function.Surjective L) (hLA : L ∘ₗ A = 0) :
    L ∘ₗ B ≠ 0 ↔ IsCompl (LinearMap.range A) (LinearMap.range B) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have hle (T : ℂ →ₗ[ℝ] V) : Module.finrank ℝ (LinearMap.range T) ≤ 2 :=
    (LinearMap.finrank_range_le T).trans_eq Complex.finrank_real_complex
  -- The range of `A` is a nonzero complex subspace, so it is a plane.
  have hA2 : Module.finrank ℝ (LinearMap.range A) = 2 := by
    obtain ⟨k, hk⟩ := J.even_finrank_of_forall_mem fun _ ↦ hA.apply_mem_range
    have h0 : Module.finrank ℝ (LinearMap.range A) ≠ 0 := fun h ↦
      hA0 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h))
    have := hle A
    omega
  -- `L` is onto, so its kernel is the range of `A`.
  have hker : LinearMap.range A = LinearMap.ker L := by
    refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 hLA) ?_
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hL, finrank_top, Complex.finrank_real_complex, hV] at h
    omega
  rw [← not_iff_not, J.not_isCompl_iff_le (fun _ ↦ hA.apply_mem_range)
    (fun _ ↦ hB.apply_mem_range) (by omega) (hle B), hker, not_not, LinearMap.range_le_ker_iff]

/-- If an endomorphism `f` anticommutes with an almost complex structure `J`, then its
generalized `0`-eigenspaces, in particular its kernel, are `J`-invariant and therefore have even
real dimension. -/
theorem even_finrank_genEigenspace_zero_of_anticommute (J : AlmostComplexStructure V)
    {f : Module.End ℝ V} (h : f * J.toLinearMap + J.toLinearMap * f = 0) (k : ℕ∞) :
    Even (Module.finrank ℝ (f.genEigenspace 0 k)) :=
  J.even_finrank_of_forall_mem fun _ hv ↦ by
    simpa using Module.End.mapsTo_genEigenspace_neg_of_anticommute h 0 k hv

/-- A maximal totally real subspace `L` of an almost complex module has real dimension equal to
the complex dimension of the ambient module: `L` is "half-dimensional". (An infinite-dimensional
module has both dimensions `0`, since `L` and `J L` span it.)

For a Heegaard diagram of genus `g`, this is the statement that the totally real tori `T_α`,
`T_β` are `g`-dimensional inside the `g`-complex-dimensional symmetric product `Sym^g(Σ)`
(Ozsváth--Szabó, [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Section 2). -/
theorem finrank_eq_complexFinrank_of_isMaximalTotallyReal
    {J : AlmostComplexStructure V} {L : Submodule ℝ V}
    (hL : IsMaximalTotallyReal J.toLinearMap L) :
    Module.finrank ℝ L = J.complexFinrank := by
  have h := hL.two_mul_finrank_eq (J.injective.comp L.subtype_injective)
  have h' := J.finrank_real_eq_two_mul_complexFinrank
  omega

/-- An odd-dimensional real module admits no almost complex structure. -/
theorem isEmpty_of_odd_finrank (h : Odd (Module.finrank ℝ V)) :
    IsEmpty (AlmostComplexStructure V) :=
  ⟨fun J => (Nat.not_odd_iff_even.mpr J.even_finrank_real) h⟩

/-- On a two-dimensional real module carrying an almost complex structure `J`, every nonzero
vector `v` and its image `J v` span the module. -/
theorem span_pair_eq_top_of_finrank_eq_two (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2) {v : V} (hv : v ≠ 0) :
    Submodule.span ℝ {v, J v} = ⊤ := by
  simpa [Matrix.range_cons_cons_empty, Set.pair_comm] using
    (J.linearIndependent_pair hv).span_eq_top_of_card_eq_finrank (by simpa using hV.symm)

/-- A nonzero real covector on a complex line is nonzero on the complex span of every
nonzero vector. -/
theorem sq_apply_add_sq_ne_zero_of_finrank_eq_two (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {v : V} (hv : v ≠ 0) : ℓ (J v) ^ 2 + ℓ v ^ 2 ≠ 0 := by
  intro h
  obtain ⟨hJv, hv'⟩ := sq_add_sq_eq_zero.1 h
  apply hℓ
  apply LinearMap.ext_on (J.span_pair_eq_top_of_finrank_eq_two hV hv)
  rintro w (rfl | rfl) <;> simp [hv', hJv]

/-- On a finite-dimensional real module of dimension at most two carrying an almost complex
structure `J`, every nonzero vector `v` and its image `J v` span the module. -/
theorem span_pair_eq_top_of_finrank_le_two [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V ≤ 2) {v : V} (hv : v ≠ 0) :
    Submodule.span ℝ {v, J v} = ⊤ :=
  J.span_pair_eq_top_of_finrank_eq_two
    (hV.antisymm (by simpa using (J.linearIndependent_pair hv).fintype_card_le_finrank)) hv

/-- On a finite-dimensional real module of dimension at most two carrying an almost complex
structure `J`, any bilinear map vanishing on `(v, v)` and `(v, J v)` for every `v` vanishes
identically. -/
theorem bilin_eq_zero_of_finrank_le_two [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V ≤ 2) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hself : ∀ v, B v v = 0) (hJ : ∀ v, B v (J v) = 0) :
    B = 0 := by
  ext v w
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1
      ((J.span_pair_eq_top_of_finrank_le_two hV hv).symm ▸ Submodule.mem_top (x := w))
    simp [hself v, hJ v]

/-- **In real dimension at most two, an almost complex structure preserves every alternating
bilinear map.** If `B` is alternating, then `B (J v) (J w) = B v w`: the defect
`B (J v) (J w) - B v w` vanishes on `(v, v)` and on `(v, J v)`, hence identically. -/
theorem bilin_apply_apply_eq_of_finrank_le_two [FiniteDimensional ℝ V]
    (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V ≤ 2) {W : Type*} [AddCommGroup W]
    [Module ℝ W] {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hB : B.IsAlt) (v w : V) : B (J v) (J w) = B v w := by
  have h := J.bilin_eq_zero_of_finrank_le_two hV
    (B := B.compl₁₂ J.toLinearMap J.toLinearMap - B) (fun u ↦ by simp [hB.self_eq_zero])
    (fun u ↦ by simp [← hB.neg u (J u)])
  simpa [sub_eq_zero] using LinearMap.congr_fun₂ h v w

/-- On a two-dimensional real module carrying an almost complex structure `J`, any bilinear map
vanishing on `(v, v)` and `(v, J v)` for every `v` vanishes identically. -/
theorem bilin_eq_zero_of_finrank_eq_two (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hself : ∀ v, B v v = 0) (hJ : ∀ v, B v (J v) = 0) :
    B = 0 :=
  have := Module.finite_of_finrank_eq_succ hV
  J.bilin_eq_zero_of_finrank_le_two hV.le hself hJ

end AlmostComplexStructure

end TauCeti
