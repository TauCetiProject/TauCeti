/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic

/-!
# Independence of embeddings in Galois cohomology of degrees one and two

For a field extension `L/K`, compatible coefficient maps along embeddings `Kˢ → Lˢ` induce
the same map on explicit `H¹` and on explicit `H²` if precomposing an embedding by an automorphism
of `Kˢ` precomposes its coefficient map by the action of that automorphism. Two embeddings differ by
such an automorphism, and conjugation of compatible pairs acts trivially on cohomology. In a tower
`K → L → E` it follows that pullback is transitive, whichever embeddings are used. In degree two the
coefficients may be arbitrary topological modules, for instance `ℤ_ℓ(2)`, and pullback along the
identity embedding of `Kˢ` is the identity (`explicitMap2_absoluteGaloisGroupMap_id`).

This is the embedding-independence consequence of the conjugation formalism in Neukirch,
Schmidt and Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5.
-/

public section

namespace TauCeti.ContCohomology

universe uK uL uE uM uN uP

variable {K : Type uK} [Field K] {L : Type uL} [Field L] [Algebra K L]

/-- Pullbacks on explicit `H¹` along embeddings of separable closures are independent of the
embedding when the coefficient maps are equivariant and precomposition by an automorphism
agrees with its action on coefficients. This follows from conjugation invariance in Neukirch,
Schmidt and Wingberg, *Cohomology of Number Fields*, Chapter I, §5. -/
theorem explicitMap1_absoluteGaloisGroupMap_eq
    {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    (F : (SeparableClosure K →ₐ[K] SeparableClosure L) → M →+ N)
    (hF : ∀ τ (g : AbsoluteGaloisGroup L) (m : M),
      F τ (absoluteGaloisGroupMap τ g • m) = g • F τ m)
    (hFcomp : ∀ τ (h : AbsoluteGaloisGroup K) (m : M),
      F (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) m = F τ (h • m))
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ)
        (F τ) continuous_of_discreteTopology (hF τ) =
      explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
        (absoluteGaloisGroupMap τ') (F τ') continuous_of_discreteTopology (hF τ') := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  exact (explicitMap1_eq_of_conj _ _ _ _ _ _ _ _ _ _ h
    (absoluteGaloisGroupMap_comp τ h) (hFcomp τ h)).symm

/-- **Pullback on explicit `H¹` along embeddings of separable closures is transitive** in a tower
`K → L → E`. If `F τ''` are coefficient maps along the embeddings `τ'' : Kˢ → Eˢ`, as in
`explicitMap1_absoluteGaloisGroupMap_eq`, and `F` at the composite of `τ` and `τ'` is the composite
of coefficient maps `f` along `τ` and `g` along `τ'`, then pullback along `τ` and then `τ'` is
pullback along any `τ''`. -/
theorem explicitMap1_explicitMap1_absoluteGaloisGroupMap
    {E : Type uE} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup E) P] [ContinuousSMul (AbsoluteGaloisGroup E) P]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {f : M →+ N}
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (absoluteGaloisGroupMap τ g • m) = g • f m)
    (τ' : SeparableClosure L →ₐ[L] SeparableClosure E) {q : N →+ P}
    (hq : ∀ (g : AbsoluteGaloisGroup E) (n : N), q (absoluteGaloisGroupMap τ' g • n) = g • q n)
    (F : (SeparableClosure K →ₐ[K] SeparableClosure E) → M →+ P)
    (hF : ∀ τ (g : AbsoluteGaloisGroup E) (m : M),
      F τ (absoluteGaloisGroupMap τ g • m) = g • F τ m)
    (hFcomp : ∀ τ (h : AbsoluteGaloisGroup K) (m : M),
      F (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) m = F τ (h • m))
    (hFτ : ∀ m, F (compSeparableClosure τ τ') m = q (f m))
    (τ'' : SeparableClosure K →ₐ[K] SeparableClosure E) (x : H1 (AbsoluteGaloisGroup K) M) :
    explicitMap1 (AbsoluteGaloisGroup L) N (AbsoluteGaloisGroup E) P (absoluteGaloisGroupMap τ')
        q continuous_of_discreteTopology hq
        (explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
          (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology hf x) =
      explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup E) P (absoluteGaloisGroupMap τ'')
        (F τ'') continuous_of_discreteTopology (hF τ'') x := by
  rw [explicitMap1_absoluteGaloisGroupMap_eq F hF hFcomp τ'' (compSeparableClosure τ τ')]
  exact DFunLike.congr_fun ((explicitMap1_comp ..).symm.trans
    (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_compSeparableClosure τ τ' g).symm)
      (AddMonoidHom.ext fun m ↦ (hFτ m).symm))) x

section DegreeTwo

variable {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]

/-- Pullbacks on explicit `H²` along embeddings of separable closures are independent of the
embedding when the coefficient maps are equivariant and precomposition by an automorphism
agrees with its action on coefficients: the degree-two counterpart of
`explicitMap1_absoluteGaloisGroupMap_eq`, for topological coefficients. -/
theorem explicitMap2_absoluteGaloisGroupMap_eq
    (F : (SeparableClosure K →ₐ[K] SeparableClosure L) → M →+ N) (hFc : ∀ τ, Continuous (F τ))
    (hF : ∀ τ (g : AbsoluteGaloisGroup L) (m : M),
      F τ (absoluteGaloisGroupMap τ g • m) = g • F τ m)
    (hFcomp : ∀ τ (h : AbsoluteGaloisGroup K) (m : M),
      F (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) m = F τ (h • m))
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ)
        (F τ) (hFc τ) (hF τ) =
      explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
        (absoluteGaloisGroupMap τ') (F τ') (hFc τ') (hF τ') := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  exact (explicitMap2_eq_of_conj _ _ _ _ _ _ _ _ _ _ _ _ h
    (absoluteGaloisGroupMap_comp τ h) (hFcomp τ h)).symm

/-- Pullback on explicit `H²` along the identity embedding of `Kˢ` is the identity if the
coefficient map is the identity. -/
theorem explicitMap2_absoluteGaloisGroupMap_id {f : M →+ M} (hfc : Continuous f)
    (hf : ∀ (g : AbsoluteGaloisGroup K) (m : M),
      f (absoluteGaloisGroupMap (AlgHom.id K _) g • m) = g • f m)
    (hfid : f = .id M) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K) M
      (absoluteGaloisGroupMap (AlgHom.id K _)) f hfc hf = .id _ :=
  (explicitMap2_congr_of_eq (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K) M
    (absoluteGaloisGroupMap (AlgHom.id K _)) (ContinuousMonoidHom.id _) f (.id M)
    (hq := continuous_id) (hψ := fun _ _ ↦ rfl)
    (ContinuousMonoidHom.ext fun _ ↦ (absoluteGaloisGroupMap_eq_iff _).2 fun _ ↦ by
      simp only [AlgHom.id_apply, ContinuousMonoidHom.id_toFun]) hfid).trans
    (explicitMap2_id (AbsoluteGaloisGroup K) M)

/-- **Pullback on explicit `H²` along embeddings of separable closures is transitive** in a tower
`K → L → E`: the degree-two counterpart of `explicitMap1_explicitMap1_absoluteGaloisGroupMap`, for
topological coefficients. -/
theorem explicitMap2_explicitMap2_absoluteGaloisGroupMap
    {E : Type uE} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction (AbsoluteGaloisGroup E) P] [ContinuousSMul (AbsoluteGaloisGroup E) P]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {f : M →+ N} (hfc : Continuous f)
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (absoluteGaloisGroupMap τ g • m) = g • f m)
    (τ' : SeparableClosure L →ₐ[L] SeparableClosure E) {q : N →+ P} (hqc : Continuous q)
    (hq : ∀ (g : AbsoluteGaloisGroup E) (n : N), q (absoluteGaloisGroupMap τ' g • n) = g • q n)
    (F : (SeparableClosure K →ₐ[K] SeparableClosure E) → M →+ P) (hFc : ∀ τ, Continuous (F τ))
    (hF : ∀ τ (g : AbsoluteGaloisGroup E) (m : M),
      F τ (absoluteGaloisGroupMap τ g • m) = g • F τ m)
    (hFcomp : ∀ τ (h : AbsoluteGaloisGroup K) (m : M),
      F (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) m = F τ (h • m))
    (hFτ : ∀ m, F (compSeparableClosure τ τ') m = q (f m))
    (τ'' : SeparableClosure K →ₐ[K] SeparableClosure E) (x : H2 (AbsoluteGaloisGroup K) M) :
    explicitMap2 (AbsoluteGaloisGroup L) N (AbsoluteGaloisGroup E) P (absoluteGaloisGroupMap τ')
        q hqc hq
        (explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
          (absoluteGaloisGroupMap τ) f hfc hf x) =
      explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup E) P (absoluteGaloisGroupMap τ'')
        (F τ'') (hFc τ'') (hF τ'') x := by
  rw [explicitMap2_absoluteGaloisGroupMap_eq F hFc hF hFcomp τ'' (compSeparableClosure τ τ')]
  exact DFunLike.congr_fun ((explicitMap2_comp ..).symm.trans
    (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_compSeparableClosure τ τ' g).symm)
      (AddMonoidHom.ext fun m ↦ (hFτ m).symm))) x

end DegreeTwo

end TauCeti.ContCohomology
