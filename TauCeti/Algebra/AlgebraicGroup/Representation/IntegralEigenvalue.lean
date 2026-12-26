/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.Algebra.Coalgebra.Subcomodule.PointsAction
import TauCeti.Algebra.Coalgebra.Comodule.Algebra.PointsAction
import TauCeti.Algebra.Coalgebra.Comodule.Eigenvalue
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.LinearAlgebra.Eigenspace.AlgHom
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.RingTheory.TensorProduct.IsIntegral

/-!
# Eigenvalues of points along integral homomorphisms

Let `φ : H₁ → H₂` be a homomorphism of commutative Hopf algebras over a field `k`, the coordinate
map of a homomorphism `f : G₂ → G₁` of affine groups (the antipode of `H₁` is not used, so `G₁` may
be an affine monoid), and let `g` be a point of `G₂`. If `φ` is
integral, for instance if `f` is an isogeny, then `G₂` has more representations than `G₁`, but their
eigenvalues are roots of the old ones: for every eigenvalue `c` of `g` on a representation of `G₂`,
some power `c ^ n` with `n ≠ 0` is an eigenvalue of `f(g)` on a finite-dimensional representation of
`G₁` (`TauCeti.Comodule.exists_pow_hasEigenvalue_endOfPoint_mapDomain`).

To see this, let `g` act by right translation on the functions on `G₂`. A matrix coefficient gives
an eigenfunction `a` for `c` that does not vanish at the identity, so no power of `a` is zero. The
function `a` is integral over the functions on `G₁`, and the eigenvalues of `g` on these are
eigenvalues of `f(g)`. An integral equation for `a` then expresses a power of `c` by them. No
finiteness, reducedness or centrality of the kernel is needed.

Consequently every property of eigenvalues that passes from `c ^ n` to `c` can be tested after `f`.
Two examples are that all eigenvalues have absolute value `1` under an embedding of the coefficient
field, and that all eigenvalues are Weil numbers of weight `0`. Other weights do not transfer: for
`q > 1` the point `diag(q ^ (1 / 4), q ^ (-1 / 4))` of `SL₂` has eigenvalues of weight `±1 / 2` on
the standard representation, whereas on every representation of `PGL₂` its image has the eigenvalues
`q ^ (m / 2)` for integers `m`, of integer weight.

## Main results

* `TauCeti.Comodule.exists_pow_hasEigenvalue_endOfPoint_mapDomain`: a power of every eigenvalue
  upstairs is an eigenvalue downstairs.
* `TauCeti.HopfAlgebra.forall_hasEigenvalue_mapDomain_iff_of_isIntegral`: transfer of a property of
  eigenvalues that passes from powers to their base.
* `TauCeti.HopfAlgebra.forall_norm_eq_one_mapDomain_iff_of_isIntegral`: transfer of absolute value
  `1` at a fixed embedding.
* `TauCeti.HopfAlgebra.forall_isPure_zero_mapDomain_iff_of_isIntegral`: transfer of purity of weight
  `0`; `TauCeti.HopfAlgebra.forall_isPure_zero_basePointsRepresentation_mapDomain_iff_of_isIntegral`
  is the form for points with values in the base field.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Theorem 5.4 and footnote 6, where the kernel is a
  finite central subgroup.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {k H₁ H₂ Ω : Type*} [Field k] [CommRing H₁] [Bialgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Field Ω] [Algebra k Ω]

/-- The case of an algebraically closed field of values of
`TauCeti.Comodule.exists_pow_hasEigenvalue_endOfPoint_mapDomain`. -/
private theorem exists_pow_hasEigenvalue_endOfPoint_mapDomain_of_isAlgClosed [IsAlgClosed Ω]
    {φ : H₁ →ₐc[k] H₂} (hφ : φ.toAlgHom.toRingHom.IsIntegral) (g : WithConv (H₂ →ₐ[k] Ω))
    {W : Type*} [AddCommGroup W] [Module k W] [Comodule k H₂ W] {c : Ω}
    (hc : Module.End.HasEigenvalue (endOfPoint W g.ofConv) c) :
    ∃ n ≠ 0, ∃ N : Subcomodule k H₁ H₁, Module.Finite k N.toSubmodule ∧
      Module.End.HasEigenvalue (endOfPoint N (BialgHom.mapDomain φ g).ofConv) (c ^ n) := by
  obtain ⟨a, ha, hca⟩ := exists_hasEigenvector_endOfPoint_regular g.ofConv hc
  let S : Set Ω := {μ | ∃ N : Subcomodule k H₁ H₁, Module.Finite k N.toSubmodule ∧
    Module.End.HasEigenvalue (endOfPoint N (BialgHom.mapDomain φ g).ofConv) μ}
  -- right translation by `g` is an algebra endomorphism `f`, and `ψ` is the scalar extension of `φ`
  let f := isRightComoduleAlgebra_regular.endOfPointAlgHom (B := H₂) g.ofConv
  let ψ : Ω ⊗[k] H₁ →ₐ[Ω] Ω ⊗[k] H₂ := Algebra.TensorProduct.map (.id Ω Ω) φ.toAlgHom
  have hψ : ψ.toLinearMap = φ.toLinearMap.baseChange Ω := by ext; simp [ψ]
  have hS (b : Ω ⊗[k] H₁) : ψ b ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace f.toLinearMap μ := by
    have hb : b ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace
        (endOfPoint H₁ (BialgHom.mapDomain φ g).ofConv) μ := by
      rw [biSup_maxGenEigenspace_endOfPoint_eq_top_of_forall_finite (S := S) _
        fun N hN μ hμ ↦ ⟨N, hN, hμ⟩]
      trivial
    have hle := Submodule.mem_map_of_mem (f := ψ.toLinearMap) hb
    simp only [Submodule.map_iSup] at hle
    refine iSup₂_mono (fun μ _ ↦ Module.End.map_genEigenspace_le _ ?_ μ ⊤) hle
    rw [hψ, BialgHom.mapDomain_apply, ofConv_toConv, BialgHom.baseChange_comp_endOfPoint_regular]
    simp [f]
  -- the counit is an algebra homomorphism that does not vanish on `a`, so `a` is not nilpotent
  let ε : Ω ⊗[k] H₂ →ₐ[Ω] Ω ⊗[k] k :=
    Algebra.TensorProduct.map (.id Ω Ω) (Bialgebra.counitAlgHom k H₂)
  have hε : ε.toLinearMap = (Coalgebra.counit (R := k) (A := H₂)).baseChange Ω := by
    ext; simp [ε]
  have : IsReduced (Ω ⊗[k] k) :=
    isReduced_of_injective _ (Algebra.TensorProduct.rid k Ω Ω).injective
  exact f.exists_pow_mem_of_isIntegralElem (φ := ψ.toRingHom) hS
    (ne_zero_of_hasEigenvalue_endOfPoint g hc) (a := a) (by simpa [f] using ha.apply_eq_smul)
    (RingHom.IsIntegral.tensorProductMap (f := AlgHom.id k Ω) (g := φ.toAlgHom)
      (RingHom.isIntegral_of_surjective _ Function.surjective_id) hφ a)
    fun hnil ↦ hca (by simpa [← hε] using (hnil.map ε).eq_zero)

/-- **Eigenvalues along an integral homomorphism.** Let `φ` be the integral coordinate map of a
homomorphism of affine groups and `g` a point of its source with values in a field. If `c` is an
eigenvalue of `g` on a representation of the source, then some power `c ^ n` with `n ≠ 0` is an
eigenvalue of the image of `g` on a finite-dimensional subrepresentation of the regular
representation of the target. -/
theorem exists_pow_hasEigenvalue_endOfPoint_mapDomain {φ : H₁ →ₐc[k] H₂}
    (hφ : φ.toAlgHom.toRingHom.IsIntegral) (g : WithConv (H₂ →ₐ[k] Ω)) {W : Type*}
    [AddCommGroup W] [Module k W] [Comodule k H₂ W] {c : Ω}
    (hc : Module.End.HasEigenvalue (endOfPoint W g.ofConv) c) :
    ∃ n ≠ 0, ∃ N : Subcomodule k H₁ H₁, Module.Finite k N.toSubmodule ∧
      Module.End.HasEigenvalue (endOfPoint N (BialgHom.mapDomain φ g).ofConv) (c ^ n) := by
  let f := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨n, hn, N, hN, h⟩ := exists_pow_hasEigenvalue_endOfPoint_mapDomain_of_isAlgClosed hφ
    (toConv (f.comp g.ofConv)) ((hasEigenvalue_endOfPoint_comp_iff g.ofConv f).2 hc)
  refine ⟨n, hn, N, hN, ?_⟩
  rw [BialgHom.mapDomain_apply, ofConv_toConv] at h ⊢
  rwa [ofConv_toConv, AlgHom.comp_assoc, ← map_pow, hasEigenvalue_endOfPoint_comp_iff] at h

end Comodule

namespace HopfAlgebra

universe u

variable {k : Type u} {H₁ H₂ K : Type*} [Field k] [CommRing H₁] [_root_.Bialgebra k H₁]
  [CommRing H₂] [_root_.HopfAlgebra k H₂] [Field K] [Algebra k K] {φ : H₁ →ₐc[k] H₂}

/-- **Transfer of eigenvalue conditions.** Let `φ` be the integral coordinate map of a homomorphism
of affine groups and `P` a property of scalars that holds for `c` as soon as it holds for some
`c ^ n` with `n ≠ 0`. Then `P` holds for the eigenvalues of a point `g` on all finite-dimensional
representations of the source if and only if it holds for the eigenvalues of the image of `g` on all
finite-dimensional representations of the target. -/
theorem forall_hasEigenvalue_mapDomain_iff_of_isIntegral
    (hφ : φ.toAlgHom.toRingHom.IsIntegral) {P : K → Prop}
    (hP : ∀ (c : K) (n : ℕ), n ≠ 0 → P (c ^ n) → P c) (g : WithConv (H₂ →ₐ[k] K)) :
    (∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₁ M] [Module.Finite k M] (c : K),
        Module.End.HasEigenvalue (Comodule.endOfPoint M (BialgHom.mapDomain φ g).ofConv) c →
          P c) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₂ M] [Module.Finite k M] (c : K),
        Module.End.HasEigenvalue (Comodule.endOfPoint M g.ofConv) c → P c := by
  refine ⟨fun h W _ _ _ _ c hc ↦ ?_, fun h M _ _ _ _ c hc ↦ ?_⟩
  · obtain ⟨n, hn, N, hN, hNc⟩ := Comodule.exists_pow_hasEigenvalue_endOfPoint_mapDomain hφ g hc
    -- the subcomodule `N` has a copy in the universe of the base field
    have : Module.Finite k N := hN
    have : Small.{u} N := Module.Finite.small k N
    have he := Comodule.baseChange_comp_endOfPoint (Comodule.toShrink k H₁ N)
      (BialgHom.mapDomain φ g).ofConv
    rw [Comodule.toShrink_toLinearMap] at he
    exact hP c n hn (h (Shrink.{u} N) _ ((hasEigenvalue_iff_of_intertwine
      (e := (Shrink.linearEquiv k N).symm.baseChange k K _ _) (LinearMap.congr_fun he) _).1 hNc))
  · let : Comodule k H₂ M := Comodule.Corestrict φ.toCoalgHom
    refine h M c ?_
    rwa [Comodule.endOfPoint_corestrict, ← ofConv_toConv (g.ofConv.comp _),
      ← BialgHom.mapDomain_apply]

/-- Let `φ` be the integral coordinate map of a homomorphism of affine groups. Under an embedding
`ι` of the field of values into a normed division ring such as `ℂ`, the eigenvalues of a point `g`
on all finite-dimensional representations of the source have absolute value `1` if and only if those
of the image of `g` on all finite-dimensional representations of the target do. -/
theorem forall_norm_eq_one_mapDomain_iff_of_isIntegral {E : Type*}
    [NormedDivisionRing E] (ι : K →+* E) (hφ : φ.toAlgHom.toRingHom.IsIntegral)
    (g : WithConv (H₂ →ₐ[k] K)) :
    (∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₁ M] [Module.Finite k M] (c : K),
        Module.End.HasEigenvalue (Comodule.endOfPoint M (BialgHom.mapDomain φ g).ofConv) c →
          ‖ι c‖ = 1) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₂ M] [Module.Finite k M] (c : K),
        Module.End.HasEigenvalue (Comodule.endOfPoint M g.ofConv) c → ‖ι c‖ = 1 :=
  forall_hasEigenvalue_mapDomain_iff_of_isIntegral hφ (P := fun c ↦ ‖ι c‖ = 1)
    (fun c n hn hc ↦ (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by simpa using hc)) g

variable [Algebra ℚ K] {q : ℝ}

/-- **Weight zero transfers along integral homomorphisms.** Let `φ` be the integral coordinate map
of a homomorphism of affine groups. A point `g` acts by endomorphisms that are pure of weight `0` on
all finite-dimensional representations of the source if and only if its image does so on all
finite-dimensional representations of the target. -/
theorem forall_isPure_zero_mapDomain_iff_of_isIntegral
    (hφ : φ.toAlgHom.toRingHom.IsIntegral) (g : WithConv (H₂ →ₐ[k] K)) :
    (∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₁ M] [Module.Finite k M],
        IsPure q 0 (Comodule.endOfPoint M (BialgHom.mapDomain φ g).ofConv)) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₂ M] [Module.Finite k M],
        IsPure q 0 (Comodule.endOfPoint M g.ofConv) := by
  -- extend the field of values to an algebraic closure, where purity is read off from eigenvalues
  let f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  have h := forall_hasEigenvalue_mapDomain_iff_of_isIntegral hφ (P := IsWeilNumber q 0)
    (fun _ _ hn ↦ (isWeilNumber_zero_pow_iff hn).1) (toConv (f.comp g.ofConv))
  refine Iff.trans ?_ (h.trans ?_)
  · refine forall_congr' fun M ↦ forall₄_congr fun _ _ _ _ ↦ ?_
    rw [← isPure_iff_forall_hasEigenvalue, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply,
      ofConv_toConv, ofConv_toConv, ofConv_toConv, AlgHom.comp_assoc,
      Comodule.isPure_endOfPoint_comp_iff]
  · refine forall_congr' fun M ↦ forall₄_congr fun _ _ _ _ ↦ ?_
    rw [← isPure_iff_forall_hasEigenvalue, ofConv_toConv, Comodule.isPure_endOfPoint_comp_iff]

/-- **Weight zero transfers along integral homomorphisms**, for points with values in the base
field: such a point acts by endomorphisms that are pure of weight `0` on all finite-dimensional
representations of the source if and only if its image does so on all finite-dimensional
representations of the target. -/
theorem forall_isPure_zero_basePointsRepresentation_mapDomain_iff_of_isIntegral
    {H₁ : Type*} [CommRing H₁] [_root_.HopfAlgebra k H₁] {φ : H₁ →ₐc[k] H₂} [Algebra ℚ k]
    (hφ : φ.toAlgHom.toRingHom.IsIntegral) (g : WithConv (H₂ →ₐ[k] k)) :
    (∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₁ M] [Module.Finite k M],
        IsPure q 0 (Comodule.basePointsRepresentation M (BialgHom.mapDomain φ g))) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H₂ M] [Module.Finite k M],
        IsPure q 0 (Comodule.basePointsRepresentation M g) := by
  simp only [Comodule.isPure_basePointsRepresentation_iff]
  exact forall_isPure_zero_mapDomain_iff_of_isIntegral hφ g

end HopfAlgebra

end TauCeti
