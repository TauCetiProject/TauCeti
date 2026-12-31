/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorGeneration
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Tensor generation for extensions of a finite group by a diagonalizable group

Let `L` be a split extension of a finite group `Γ` by the diagonalizable group `D(G)` of a
commutative group `G`, over a commutative ring `R`. For example, `L` can be the semidirect product
of a split torus with a finite group which acts on its characters. This is the L-group of a torus,
with a finite quotient of the Galois group. The order of `Γ` is not assumed to be invertible in `R`.

If `G` is finitely generated, then there is one representation `U` of `L` on a finite projective
`R`-module with the following property. For every commutative `R`-algebra `A` in the universe of
`R`, every representation `V` of `L` over `A` on a finite projective module has a left resolution
whose terms are retracts of finite direct sums of tensor powers `(A ⊗ U)^{⊗ n}`, `n ≥ 0`. The only
weights of `D(G)` on the terms are the finitely many weights of `V`. Duals of `U` are not used, and
the resolution may be unbounded.

The representation `U` is the sum over a finite family of weights `wt`, which generates `G` as a
monoid and contains `1`, of the inductions of the characters `wt i` from `D(G)` to `L`. More
generally, it suffices that the weights which split off `U` generate `G` as a monoid, and that the
`Γ`-orbit of one weight vector is split off `U` freely. The second condition passes to tensor
products with a representation off which some weight splits, and the weight of the orbit is
multiplied by that weight. So for every `g` the `Γ`-orbit of some vector of weight `g` is split off
a tensor power of `U` freely. Then the induction of `g` is a retract of this tensor power, and every
finitely generated representation is a quotient of a finite sum of such inductions.

## Main results

The first four are in the namespace `TauCeti.ConstantGroup.IsSplitExtension`, and the last one is
in the namespace `TauCeti.ConstantGroup`.

* `nonempty_retract_biproduct`: a representation with a free orbit basis is a retract of a sum of
  representations in which the orbits of vectors of its weights are split off freely.
* `exists_tensorPowRetractHull_surjective`: covers by retracts of sums of tensor powers of `U`.
* `exists_isLeftResolution_tensorPowRetractHull`: the criterion for generation above.
* `exists_forall_exists_isLeftResolution_tensorPowRetractHull`: the existence of `U`.
* `exists_forall_exists_isLeftResolution_tensorPowRetractHull_semidirectProduct`: the existence of
  `U` for the semidirect product `D(G) ⋊ Γ`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for
  the reduction to tensor powers of one representation of the L-group.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 and I.3.
-/

public section

open CategoryTheory MonoidalCategory Limits TensorProduct WithConv TauCeti.Comodule
  TauCeti.FGComoduleCat

universe u v w x

namespace TauCeti

namespace ConstantGroup

section FGComoduleCat

variable {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C] [HopfAlgebra R C] {G : Type w}
  [Monoid G] {Γ : Type*} [Monoid Γ] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)}

/-- If the orbit of a vector of weight `g` is split off `M` freely, then the weight `g` splits off
the restriction of `M` to `D(G)`. -/
theorem HasSplitOrbitWeight.hasSplitWeight_corestrict_obj {M : FGComoduleCat.{u, v, x} R C} {g : G}
    (hM : HasSplitOrbitWeight f s M g) :
    HasSplitWeight R G ((corestrict f.toCoalgHom).obj M) g :=
  -- The comodule underlying `(corestrict f.toCoalgHom).obj M` is by definition `M` with the
  -- comodule structure `Corestrict f.toCoalgHom`.
  hM.hasSplitWeight

/-- The tensor product of finitely generated representations: if the orbit of a vector of weight `g`
is split off `M` freely and the weight `g'` splits off `N`, then the orbit of a vector of weight
`g * g'` is split off `M ⊗ N` freely. -/
theorem HasSplitOrbitWeight.tensorObj {M N : FGComoduleCat.{u, v, u} R C} {g g' : G}
    (hM : HasSplitOrbitWeight f s M g)
    (hN : HasSplitWeight R G ((corestrict f.toCoalgHom).obj N) g') :
    HasSplitOrbitWeight f s ↑(M ⊗ N) (g * g') :=
  -- The tensor product `M ⊗ N` in the monoidal category is by definition `M ⊗[R] N` with the
  -- comodule structure `Comodule.tensor`, and `(corestrict f.toCoalgHom).obj N` is `N` with the
  -- comodule structure `Corestrict f.toCoalgHom`.
  hM.tensor hN

/-- If the weights in `S` split off `U` and the orbit of a vector of weight `g₀` is split off `U`
freely, then for each `g` in the submonoid generated by `S` the orbit of some vector of weight
`g₀ * g` is split off a tensor power of `U` freely. -/
theorem exists_hasSplitOrbitWeight_tensorPow {U : FGComoduleCat.{u, v, u} R C} {S : Set G}
    (hS : ∀ g ∈ S, HasSplitWeight R G ((corestrict f.toCoalgHom).obj U) g) {g₀ : G}
    (hg₀ : HasSplitOrbitWeight f s U g₀) {g : G} (hg : g ∈ Submonoid.closure S) :
    ∃ n, HasSplitOrbitWeight f s (tensorPow U n : FGComoduleCat.{u, v, u} R C) (g₀ * g) := by
  obtain ⟨n, hn⟩ := exists_hasSplitWeight_tensorPow hS hg
  let e := (corestrict.{u, v, max u w, u} f.toCoalgHom).mapTensorPowIso U n
  have hw := hn.of_leftInverse e.inv.hom e.hom.hom.toLinearMap fun x ↦ by
    have := ConcreteCategory.congr_hom e.inv_hom_id x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  refine ⟨n + 1, ?_⟩
  rw [tensorPow_succ]
  exact hg₀.tensorObj hw

end FGComoduleCat

/-- A basis indexed by `ι × Γ` of a finite free module in the universe of `R`, for a finite group
`Γ` in any universe. -/
private noncomputable def orbitBasis (R : Type*) [Semiring R] (ι Γ : Type*) [Finite ι] [Finite Γ] :
    Module.Basis (ι × Γ) R (ι × Fin (Nat.card Γ) → R) :=
  (Pi.basisFun R _).reindex ((Equiv.refl ι).prodCongr (Finite.equivFin Γ).symm)

namespace IsSplitExtension

section Cover

variable {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C] [HopfAlgebra R C] {G : Type w}
  [CommMonoid G] {Γ : Type*} [Monoid Γ] [Finite Γ] [MulAction Γ G]
  {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h

/-- **Covers.** For every finitely generated representation `V` there is a finite family `wt` of
weights of `V`, such that every representation with a free orbit basis with weights `wt` has a
surjection onto `V`. Such representations are given by `orbitComodule`. -/
theorem exists_forall_isFreeOrbitBasis_exists_surjective (V : FGComoduleCat.{u, v, x} R C) :
    ∃ (n : ℕ) (wt : Fin n → G),
      (∀ i, weightSpace R G ((corestrict f.toCoalgHom).obj V) (wt i) ≠ ⊥) ∧
      ∀ (E : FGComoduleCat.{u, v, x} R C) (b : Module.Basis (Fin n × Γ) R E),
        IsFreeOrbitBasis f s b wt → ∃ p : E ⟶ V, Function.Surjective p := by
  let V' := (corestrict f.toCoalgHom).obj V
  have hfin := finite_setOf_weightSpace_ne_bot R G V'
  obtain ⟨k, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let t := hfin.toFinset
  have ht : HasWeightsIn R G V' t :=
    (hasWeightsIn_setOf_weightSpace_ne_bot R G V').mono (by simp [t])
  let e := (Finite.equivFin (Fin k × t)).symm
  refine ⟨Nat.card (Fin k × t), fun i ↦ (e i).2, fun i ↦ hfin.mem_toFinset.mp (e i).2.property,
    fun E b hb ↦ ?_⟩
  let p : E ⟶ V := ofHom <| h.orbitHom hb (fun i ↦ weightProj R G V' (e i).2 (x (e i).1)) fun i ↦
    (DiagonalizableGroup.weightSpace_eq_weightSpace_corestrict_obj V f.toCoalgHom _).ge
      (weightProj_mem_weightSpace (R := R) (G := G) (V := (corestrict f.toCoalgHom).obj V) _ _)
  refine ⟨p, (LinearMap.range_eq_top (f := p.hom.toLinearMap)).mp (top_unique ?_)⟩
  rw [← hx, Submodule.span_le]
  rintro - ⟨j, rfl⟩
  have hsum : ∑ g ∈ t, weightProj R G V' g (x j) = x j := ht.sum_weightProj (V := V') (x j)
  rw [SetLike.mem_coe, ← hsum]
  refine Submodule.sum_mem _ fun g hg ↦ ⟨b (e.symm (j, ⟨g, hg⟩), 1), ?_⟩
  rw [hom_toLinearMap_apply]
  refine ((ofHom_apply _ _).trans (h.orbitHom_basis hb _ _ _)).trans ?_
  simp only [map_one, Equiv.apply_symm_apply]
  -- `rw` does not apply, since the weight projection is a map on the carrier of `V'`, which is by
  -- definition that of `V`.
  exact one_apply_eq_self _

end Cover

section OrbitRepresentation

variable {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C] [HopfAlgebra R C] {G : Type w}
  [CommMonoid G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h in
/-- For every finite family `wt` of weights there is a finitely generated representation on a
projective module with a free orbit basis with weights `wt`, namely `orbitComodule`. -/
private theorem exists_isProjective_isFreeOrbitBasis {n : ℕ} (wt : Fin n → G) :
    ∃ E : FGComoduleCat.{u, v, u} R C, isProjective R C E ∧
      ∃ b : Module.Basis (Fin n × Γ) R E, IsFreeOrbitBasis f s b wt := by
  let b := orbitBasis R (Fin n) Γ
  let := h.orbitComodule b wt
  -- The carrier of `of M` is by definition `M`, so `b` is a basis of it.
  let E : FGComoduleCat.{u, v, u} R C := of (Fin n × Fin (Nat.card Γ) → R)
  let b' : Module.Basis (Fin n × Γ) R E := b
  exact ⟨E, (isProjective_iff E).mpr (.of_basis b'), b', h.isFreeOrbitBasis_orbitComodule b wt⟩

end OrbitRepresentation

section Retract

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C] {G : Type w}
  [CommMonoid G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h

/-- **Retracts of sums.** Let `E` be a representation with a free orbit basis with weights `wt`. If
for each `i` the orbit of a vector of weight `wt i` is split off `X i` freely, then `E` is a retract
of the sum of the `X i`. -/
theorem nonempty_retract_biproduct {ι : Type*} [Finite ι] {E : FGComoduleCat.{u, v, x} R C}
    {b : Module.Basis (ι × Γ) R E} {wt : ι → G} (hb : IsFreeOrbitBasis f s b wt)
    (X : ι → FGComoduleCat.{u, v, x} R C) (hX : ∀ i, HasSplitOrbitWeight f s (X i) (wt i)) :
    Nonempty (Retract E (⨁ X)) := by
  classical
  let := Fintype.ofFinite Γ
  let := Fintype.ofFinite ι
  choose v hv φ hφ hφ' using fun i ↦ hasSplitOrbitWeight_iff.mp (hX i)
  -- `i j` sends `b (j, 1)` to `v j` and `b (k, 1)` to `0` for `k ≠ j`, and `r j` sends `v j` to
  -- `b (j, 1)`.
  let i (j : ι) : E ⟶ X j :=
    ofHom <| h.orbitHom hb (Pi.single (M := fun _ ↦ X j) j (v j)) fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa using hv k
      · simp [hk]
  let r (j : ι) : X j ⟶ E := ofHom <| h.sumConjHom (φ j) (hb.mem j)
  refine ⟨⟨biproduct.lift i, biproduct.desc r, ?_⟩⟩
  rw [biproduct.lift_desc]
  have hj (j k : ι) : r j (i j (b (k, 1))) = if j = k then b (k, 1) else 0 := by
    have hi : i j (b (k, 1)) = Pi.single (M := fun _ ↦ X j) j (v j) k :=
      (ofHom_apply _ _).trans <| by rw [h.orbitHom_basis, map_one, map_one, one_apply_eq_self]
    have hr (x : X j) : r j x = h.sumConjHom (φ j) (hb.mem j) x := ofHom_apply _ x
    rw [hi, hr]
    split_ifs with hjk
    · subst hjk
      rw [Pi.single_eq_same, h.sumConjHom_apply_of_dual (hv j) (hφ j) (hφ' j) (hb.mem j)]
    · rw [Pi.single_eq_of_ne (Ne.symm hjk), map_zero]
  have key := hb.hom_ext (φ := (∑ j, i j ≫ r j).hom) (ψ := (𝟙 E : E ⟶ E).hom) fun k ↦ by
    rw [← Comodule.Hom.coe_toLinearMap, ← Comodule.Hom.coe_toLinearMap, hom_toLinearMap_apply,
      hom_toLinearMap_apply, FGComoduleCat.sum_apply, ConcreteCategory.id_apply]
    simp only [ConcreteCategory.comp_apply, hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact ConcreteCategory.hom_ext _ _ fun x ↦ DFunLike.congr_fun key x

end Retract

section Resolution

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C] {G : Type w}
  [CommGroup G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h in
/-- **Covers by sums of tensor powers.** Let `U` be a finitely generated representation of `L`, such
that the weights which split off `U` generate `G` as a monoid, and such that the `Γ`-orbit of one
weight vector is split off `U` freely. Then every finitely generated representation `X` is a
quotient of a representation on a finite projective module which is a retract of a finite sum of
tensor powers of `U` and has only weights which occur in `X`. -/
theorem exists_tensorPowRetractHull_surjective (U : FGComoduleCat.{u, v, u} R C) {S : Set G}
    (hS : ∀ g ∈ S, HasSplitWeight R G ((corestrict f.toCoalgHom).obj U) g)
    (hS' : Submonoid.closure S = ⊤) {g₀ : G} (hg₀ : HasSplitOrbitWeight f s U g₀)
    (X : FGComoduleCat.{u, v, u} R C) :
    ∃ E : FGComoduleCat.{u, v, u} R C, isProjective R C E ∧ tensorPowRetractHull U E ∧
      HasWeightsIn R G ((corestrict f.toCoalgHom).obj E)
        {g | weightSpace R G ((corestrict f.toCoalgHom).obj X) g ≠ ⊥} ∧
      ∃ p : E ⟶ X, Function.Surjective p := by
  obtain ⟨n, wt, hwt, hcover⟩ := h.exists_forall_isFreeOrbitBasis_exists_surjective X
  obtain ⟨E, hE, b, hb⟩ := h.exists_isProjective_isFreeOrbitBasis wt
  choose a ha using fun i ↦ exists_hasSplitOrbitWeight_tensorPow hS hg₀ (g := g₀⁻¹ * wt i)
    (hS' ▸ Submonoid.mem_top _)
  simp only [mul_inv_cancel_left] at ha
  have : Module.Projective R E := (isProjective_iff E).mp hE
  refine ⟨E, hE,
    (tensorPowRetractHull_iff U E).mpr ⟨Fin n, inferInstance, a,
      h.nonempty_retract_biproduct hb _ ha⟩, ?_, hcover E b hb⟩
  -- The carrier of `(corestrict f.toCoalgHom).obj E` is by definition that of `E`, so that `b` is a
  -- basis of it.
  refine Module.Basis.hasWeightsIn (V := (corestrict f.toCoalgHom).obj E) b
    (fun q ↦ (DiagonalizableGroup.weightSpace_eq_weightSpace_corestrict_obj E _ _).le
      (h.basis_mem_weightSpace hb q)) fun q ↦ ?_
  have hq := hwt q.1
  rw [Set.mem_ofPred_eq]
  rw [← DiagonalizableGroup.weightSpace_eq_weightSpace_corestrict_obj] at hq ⊢
  exact h.weightSpace_smul_ne_bot q.2 hq

include h in
/-- **A criterion for tensor generation.** Let `U` be a finitely generated representation of `L`,
such that the weights which split off `U` generate `G` as a monoid, and such that the `Γ`-orbit of
one weight vector is split off `U` freely. Then every representation `V` on a finite projective
module has a left resolution whose terms are retracts of finite sums of tensor powers of `U`, and
have only weights which occur in `V`. -/
theorem exists_isLeftResolution_tensorPowRetractHull (U : FGComoduleCat.{u, v, u} R C) {S : Set G}
    (hS : ∀ g ∈ S, HasSplitWeight R G ((corestrict f.toCoalgHom).obj U) g)
    (hS' : Submonoid.closure S = ⊤) {g₀ : G} (hg₀ : HasSplitOrbitWeight f s U g₀)
    (V : FGComoduleCat.{u, v, u} R C) (hV : isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, u} R C) ℕ) (ε : K.X 0 ⟶ V),
      FGComoduleCat.IsLeftResolution ε ∧ ∀ n, tensorPowRetractHull U (K.X n) ∧
        HasWeightsIn R G ((corestrict f.toCoalgHom).obj (K.X n))
          {g | weightSpace R G ((corestrict f.toCoalgHom).obj V) g ≠ ⊥} := by
  let T : Set G := {g | weightSpace R G ((corestrict f.toCoalgHom).obj V) g ≠ ⊥}
  refine (exists_isLeftResolution
    (fun X ↦ HasWeightsIn R G ((corestrict f.toCoalgHom).obj X) T)
    (fun X ↦ isProjective R C X ∧ tensorPowRetractHull U X ∧
      HasWeightsIn R G ((corestrict f.toCoalgHom).obj X) T)
    -- By definition `(corestrict _).map i` is the same map of sets as `i` (`corestrict_map_apply`).
    (fun X Y i hi hY ↦ hY.of_injective ((corestrict f.toCoalgHom).map i).hom hi)
    (fun X hX ↦ ⟨hX.1, hX.2.2⟩) (fun X _ hXT ↦ ?_) V hV
    (hasWeightsIn_setOf_weightSpace_ne_bot R G _)).imp
      fun K ↦ Exists.imp fun ε hK ↦ ⟨hK.1, fun n ↦ (hK.2 n).2⟩
  obtain ⟨E, hE, hUE, hEX, p, hp⟩ := h.exists_tensorPowRetractHull_surjective U hS hS' hg₀ X
  exact ⟨E, ⟨hE, hUE, hEX.mono (hasWeightsIn_iff_subset.mp hXT)⟩, p, hp⟩

end Resolution

section Generator

variable {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C] [HopfAlgebra R C] {G : Type w}
  [CommMonoid G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h

/-- If `G` is finitely generated, then there is a representation `U` on a finite projective module
and a finite nonempty family of weights which generates `G` as a monoid, such that for each of
these weights the `Γ`-orbit of some weight vector is split off `U` freely. -/
theorem exists_isProjective_forall_hasSplitOrbitWeight [IsMulFG G] :
    ∃ U : FGComoduleCat.{u, v, u} R C, isProjective R C U ∧ ∃ (n : ℕ) (wt : Fin (n + 1) → G),
      Submonoid.closure (Set.range wt) = ⊤ ∧ ∀ i, HasSplitOrbitWeight f s U (wt i) := by
  obtain ⟨S, hS, hwt⟩ := Monoid.exists_finite_of_isMulFG G
  obtain ⟨n, wt₀, -, rfl⟩ := hS.fin_param
  -- Adjoining the weight `1` makes the family of weights nonempty.
  let wt : Fin (n + 1) → G := Fin.cons 1 wt₀
  have hwt' : Submonoid.closure (Set.range wt) = ⊤ :=
    top_unique (hwt ▸ Submonoid.closure_mono (Set.range_subset_iff.mpr fun i ↦ ⟨i.succ, rfl⟩))
  obtain ⟨U, hU, b, hb⟩ := h.exists_isProjective_isFreeOrbitBasis wt
  exact ⟨U, hU, n, wt, hwt', hb.hasSplitOrbitWeight⟩

end Generator

section Existence

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C] {G : Type w}
  [CommGroup G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h in
/-- **An integral tensor generator.** Let `L` be a split extension of a finite group `Γ` by `D(G)`,
with `G` finitely generated. There is a single representation `U` of `L` over `R` on a finite
projective module, such that for every `R`-algebra `A` in the universe of `R`, every representation
`V` of `L` over `A` on a finite projective module has a left resolution whose terms are retracts of
finite sums of tensor powers of `A ⊗[R] U`, and have only weights which occur in `V`. -/
theorem exists_forall_exists_isLeftResolution_tensorPowRetractHull [IsMulFG G] :
    ∃ U : FGComoduleCat.{u, v, u} R C, isProjective R C U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (V : FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)),
        isProjective A _ V →
        ∃ (K : ChainComplex (FGComoduleCat.{u, max u v, u} A (A ⊗[R] C)) ℕ) (ε : K.X 0 ⟶ V),
          FGComoduleCat.IsLeftResolution ε ∧ ∀ n,
            tensorPowRetractHull ((FGComoduleCat.baseChange R C A).obj U) (K.X n) ∧
            HasWeightsIn A G ((corestrict (f.monoidAlgebraBaseChange A).toCoalgHom).obj (K.X n))
              {g | weightSpace A G
                ((corestrict (f.monoidAlgebraBaseChange A).toCoalgHom).obj V) g ≠ ⊥} := by
  obtain ⟨U, hU, n, wt, hwt, hUwt⟩ := h.exists_isProjective_forall_hasSplitOrbitWeight
  refine ⟨U, hU, fun A _ _ V hV ↦ ?_⟩
  have hU' (i : Fin (n + 1)) : HasSplitOrbitWeight (f.monoidAlgebraBaseChange A)
      ((AlgHom.pointsBaseChange A).comp s) ((FGComoduleCat.baseChange R C A).obj U) (wt i) :=
    -- The object `(FGComoduleCat.baseChange R C A).obj U` is by definition `A ⊗[R] U` with the
    -- comodule structure `Comodule.baseChange A`.
    (hUwt i).monoidAlgebraBaseChange A
  exact (h.monoidAlgebraBaseChange A).exists_isLeftResolution_tensorPowRetractHull
    ((FGComoduleCat.baseChange R C A).obj U) (S := Set.range wt)
    (Set.forall_mem_range.mpr fun i ↦ (hU' i).hasSplitWeight_corestrict_obj) hwt (hU' 0) V hV

end Existence

end IsSplitExtension

section SemidirectProduct

/-- **An integral tensor generator for `D(G) ⋊ Γ`.** Let a finite group `Γ` act on a finitely
generated commutative group `G` by automorphisms. There is a single representation `U` of the group
scheme `D(G) ⋊ Γ` over `R` on a finite projective module, such that for every `R`-algebra `A` in the
universe of `R`, every representation `V` of `D(G) ⋊ Γ` over `A` on a finite projective module has a
left resolution whose terms are retracts of finite sums of tensor powers of `A ⊗[R] U`, and have
only weights which occur in `V`. -/
theorem exists_forall_exists_isLeftResolution_tensorPowRetractHull_semidirectProduct
    (R : Type u) [CommRing R] (Γ : Type u) [Group Γ] [Finite Γ] (G : Type u) [CommGroup G]
    [IsMulFG G] [MulDistribMulAction Γ G] :
    letI L := (action (DiagonalizableGroup.monoidAlgebraAut R Γ G)).coordinateHopfAlgebra
    letI f := (action (DiagonalizableGroup.monoidAlgebraAut R Γ G)).coordinateInl.hom
    ∃ U : FGComoduleCat.{u, u, u} R L, isProjective R L U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (V : FGComoduleCat.{u, u, u} A (A ⊗[R] L)),
        isProjective A _ V →
        ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] L)) ℕ) (ε : K.X 0 ⟶ V),
          FGComoduleCat.IsLeftResolution ε ∧ ∀ n,
            tensorPowRetractHull ((FGComoduleCat.baseChange R L A).obj U) (K.X n) ∧
            HasWeightsIn A G ((corestrict (f.monoidAlgebraBaseChange A).toCoalgHom).obj (K.X n))
              {g | weightSpace A G
                ((corestrict (f.monoidAlgebraBaseChange A).toCoalgHom).obj V) g ≠ ⊥} :=
  (isSplitExtension_semidirectProduct_monoidAlgebraAut R Γ
    G).exists_forall_exists_isLeftResolution_tensorPowRetractHull

end SemidirectProduct

end ConstantGroup

end TauCeti
