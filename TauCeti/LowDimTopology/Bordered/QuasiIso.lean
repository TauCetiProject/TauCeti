/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.BalancedTensor

/-!
# Quasi-isomorphism invariance of the box tensor product

Let `(A, d)` be a differential algebra over a ring `R` of characteristic two, with idempotent
cycles `ι s`, and let `N` be a type `D` structure over `A` whose coefficients strictly increase a
height `h : X → ℕ` on its generators: `coeff x y ≠ 0` only when `h x < h y`. This is the
hypothesis of `TauCeti.TypeDStructure.isBounded_of_lt`, under which `N` is bounded. This file
proves that the box tensor product `M ⊠ N` with differential right modules `M` preserves
quasi-isomorphisms, and hence so does the tensor product `M ⊗_A (A ⊠ N)` with the induced module.

An equivariant map `f : M → M'` acts on box tensor products entrywise,
`(f ⊠ 1) φ = f ∘ φ` (`TauCeti.TypeDStructure.boxTensorMap`), and when `f` commutes with the
differentials so does `f ⊠ 1`. The main results are:

* **Acyclicity.** If `M` is acyclic, so is `M ⊠ N`
  (`TauCeti.TypeDStructure.ker_le_range_boxTensorDifferential`). The height filters `M ⊠ N`: the
  box differential of a row vector supported in heights `≥ k` is again supported there, and on the
  generators of height exactly `k` it is `dM` entrywise, since no coefficient joins two generators
  of the same height. So a cycle supported in heights `≥ k` has components of height `k` which are
  cycles of `M`, hence boundaries; subtracting the box differential of their primitives leaves a
  cycle supported in heights `≥ k + 1`, and induction on `k` concludes.
* **Quasi-isomorphism invariance.** If `f` induces a bijection on homology, so does `f ⊠ 1`
  (`TauCeti.TypeDStructure.bijective_homologyMap_boxTensorMap`). The mapping cone of `f`, a
  differential right module (`TauCeti.IsUngradedDGRightModule.mappingCone`), is acyclic, so its
  box tensor product with `N` is acyclic, and that box tensor product is the mapping cone of
  `f ⊠ 1`.
* **The tensor product with the induced module.** Through the identification
  `M ⊗_A (A ⊠ N) ≅ M ⊠ N` (`TauCeti.TypeDStructure.balancedTensorEquiv`), which is natural in `M`,
  the functor `M ↦ M ⊗_A (A ⊠ N)` preserves quasi-isomorphisms
  (`TauCeti.TypeDStructure.bijective_homologyMap_balancedTensorProduct_map`): the induced module
  `A ⊠ N` is K-flat. This is the property that lets `M ⊗_A (A ⊠ N)`, and so `M ⊠ N`, stand for the
  derived tensor product of `M` with `A ⊠ N`: replacing `M` by a quasi-isomorphic module does not
  change its homology.

## Main definitions

* `TauCeti.TypeDStructure.boxTensorMap`: the map `f ⊠ 1 : M ⊠ N → M' ⊠ N` induced by an
  equivariant map `f : M → M'`.

## Main results

* `TauCeti.TypeDStructure.boxTensorMap_comp_boxTensorDifferential`: `f ⊠ 1` is a chain map when
  `f` is.
* `TauCeti.TypeDStructure.ker_le_range_boxTensorDifferential`: `M ⊠ N` is acyclic when `M` is.
* `TauCeti.TypeDStructure.bijective_homologyMap_boxTensorMap`: `f ⊠ 1` is a quasi-isomorphism when
  `f` is.
* `TauCeti.TypeDStructure.bijective_homologyMap_balancedTensorProduct_map`: `f ⊗ 1` on
  `M ⊗_A (A ⊠ N)` is a quasi-isomorphism when `f` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (boundedness of type `D` structures, and the box tensor product as a model of the
  derived tensor product).
-/

public section

open MulOpposite LinearMap

namespace TauCeti

namespace TypeDStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X : Type*} [Fintype X] {N : TypeDStructure d ι X}
  {M M' M'' : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [SMulCommClass R Aᵐᵒᵖ M']
  [AddCommGroup M''] [Module R M''] [Module Aᵐᵒᵖ M''] [SMulCommClass R Aᵐᵒᵖ M'']

/-! ### The map induced by a map of modules -/

section BoxTensorMap

variable (N) in
/-- The map `f ⊠ 1 : M ⊠ N → M' ⊠ N` induced by an equivariant map `f : M → M'`, acting on row
vectors entrywise: `(f ⊠ 1) φ = f ∘ φ`, that is `(f ⊠ 1) (m ⊗ x) = f m ⊗ x`. -/
def boxTensorMap (f : M →ₗ[R] M') (hf : ∀ (a : A) m, f (op a • m) = op a • f m) :
    N.boxTensor M →ₗ[R] N.boxTensor M' :=
  (f.compLeft X).restrict fun φ hφ => mem_boxTensor_iff.mpr fun x => by
    rw [compLeft_apply, Function.comp_apply, ← hf, mem_boxTensor_iff.mp hφ x]

@[simp]
theorem coe_boxTensorMap_apply (f : M →ₗ[R] M') (hf : ∀ (a : A) m, f (op a • m) = op a • f m)
    (φ : N.boxTensor M) :
    (N.boxTensorMap f hf φ : X → M') = fun x => f ((φ : X → M) x) :=
  (rfl)

variable (N) in
/-- The identity of `M` induces the identity of `M ⊠ N`. -/
@[simp]
theorem boxTensorMap_id :
    N.boxTensorMap (LinearMap.id : M →ₗ[R] M) (fun _ _ => rfl) = LinearMap.id :=
  (rfl)

variable (N) in
/-- The map induced by a composite is the composite of the induced maps. -/
theorem boxTensorMap_comp (g : M' →ₗ[R] M'') (f : M →ₗ[R] M')
    (hg : ∀ (a : A) m, g (op a • m) = op a • g m) (hf : ∀ (a : A) m, f (op a • m) = op a • f m) :
    N.boxTensorMap (g ∘ₗ f) (fun a m => by rw [comp_apply, hf, hg, comp_apply]) =
      N.boxTensorMap g hg ∘ₗ N.boxTensorMap f hf :=
  (rfl)

/-- An equivariant map `f` commuting with the differentials commutes with the box tensor
differentials on row vectors: `∂ (f ∘ φ) = f ∘ ∂ φ`. -/
theorem boxDifferential_compLeft {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'} (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) (φ : X → M) :
    N.boxDifferential dM' (f.compLeft X φ) = f.compLeft X (N.boxDifferential dM φ) := by
  ext y
  simp only [compLeft_apply, Function.comp_apply, boxDifferential_apply, Pi.add_apply,
    continuationMap_apply (R := R) N.coeff, map_add, map_sum, hf, ← comp_apply dM' f, ← hfd,
    comp_apply]

/-- **`f ⊠ 1` is a chain map** when `f` is an equivariant map commuting with the differentials. -/
theorem boxTensorMap_comp_boxTensorDifferential (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    {dM' : M' →ₗ[R] M'} (hM : IsUngradedDGRightModule d dM)
    (hM' : IsUngradedDGRightModule d dM') (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) :
    N.boxTensorMap f hf ∘ₗ N.boxTensorDifferential hι hM =
      N.boxTensorDifferential hι hM' ∘ₗ N.boxTensorMap f hf :=
  LinearMap.ext fun φ => Subtype.ext <| by
    simp only [comp_apply, coe_boxTensorMap_apply, coe_boxTensorDifferential_apply]
    exact (boxDifferential_compLeft f hf hfd (φ : X → M)).symm

/-- The differential of `M ⊠ N` squares to zero, as an equation of linear maps. -/
theorem boxTensorDifferential_comp_self [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) :
    N.boxTensorDifferential hι hM ∘ₗ N.boxTensorDifferential hι hM = 0 :=
  LinearMap.ext (N.boxTensorDifferential_boxTensorDifferential hι hM)

end BoxTensorMap

/-! ### Acyclicity -/

section Acyclic

variable {h : X → ℕ}

/-- The part `φ ⬝ δ` of the box differential vanishes at a generator `y` when `φ` vanishes at every
generator below `y`, since the coefficients increase the height. -/
private theorem continuationMap_coeff_apply_eq_zero (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    {φ : X → M} {y : X} (hφ : ∀ x, h x < h y → φ x = 0) :
    continuationMap R M N.coeff φ y = 0 := by
  rw [continuationMap_apply (R := R) (M := M) N.coeff]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxy : N.coeff x y = 0
  · rw [hxy, op_zero, zero_smul]
  · rw [hφ x (hh x y hxy), smul_zero]

/-- **The inductive step.** A cycle of the box differential which vanishes on the generators of
height `< k` is a boundary, provided every generator has height `< k + n`. Its components of
height `k` are cycles of `M`; subtracting the box differential of their primitives, placed in the
summands of the idempotents, leaves a cycle vanishing on the generators of height `< k + 1`. -/
private theorem exists_boxDifferential_eq [CharP R 2] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM)
    (hMex : ker dM ≤ range dM) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (n : ℕ) :
    ∀ k, (∀ x, h x < k + n) → ∀ φ ∈ N.boxTensor M, N.boxDifferential dM φ = 0 →
      (∀ x, h x < k → φ x = 0) → ∃ ψ ∈ N.boxTensor M, N.boxDifferential dM ψ = φ := by
  induction n with
  | zero =>
    intro k hk φ _ _ hφk
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (funext fun x => hφk x (hk x)).symm
  | succ n ih =>
    intro k hk φ hφ hcyc hφk
    -- The components of `φ` of height `k` are cycles of `M`, so they have primitives `p`.
    have hprim : ∀ y, h y = k → ∃ p, dM p = φ y := by
      intro y hy
      refine hMex (mem_ker.mpr ?_)
      have hy' := congrFun hcyc y
      rwa [boxDifferential_apply, Pi.add_apply, continuationMap_coeff_apply_eq_zero hh
        (fun x hx => hφk x (hy ▸ hx)), add_zero] at hy'
    choose! p hp using hprim
    let ψ₀ : X → M := fun y => if h y = k then op (ι (N.idem y)) • p y else 0
    have hψ₀ : ψ₀ ∈ N.boxTensor M := mem_boxTensor_iff.mpr fun y => by
      by_cases hy : h y = k
      · simp only [ψ₀, ite_eq_left hy, smul_smul, ← op_mul, (hidem _).eq]
      · simp only [ψ₀, ite_eq_right hy, smul_zero]
    -- On the generators of height at most `k`, the box differential of `ψ₀` is `dM ψ₀`.
    have hdψ₀ : ∀ y, h y ≤ k → N.boxDifferential dM ψ₀ y = dM (ψ₀ y) := by
      intro y hy
      rw [boxDifferential_apply, Pi.add_apply, continuationMap_coeff_apply_eq_zero hh
        (fun x hx => ite_eq_right (by omega)), add_zero]
    obtain ⟨ψ₁, hψ₁, hdψ₁⟩ := ih (k + 1) (fun x => by have := hk x; omega)
      (φ - N.boxDifferential dM ψ₀) (sub_mem hφ (N.boxDifferential_mem_boxTensor hι hM hψ₀))
      (by rw [map_sub, hcyc, N.boxDifferential_boxDifferential hM, sub_zero]) <| by
        intro y hy
        rw [Pi.sub_apply, hdψ₀ y (by omega), sub_eq_zero]
        by_cases hyk : h y = k
        · rw [show ψ₀ y = op (ι (N.idem y)) • p y from ite_eq_left hyk, hM.map_smul, hι, op_zero,
            zero_smul, add_zero, hp y hyk, mem_boxTensor_iff.mp hφ y]
        · rw [show ψ₀ y = 0 from ite_eq_right hyk, map_zero, hφk y (by omega)]
    exact ⟨ψ₀ + ψ₁, add_mem hψ₀ hψ₁, by rw [map_add, hdψ₁, add_sub_cancel]⟩

/-- **The box tensor product of an acyclic module is acyclic.** If the differential module `M` is
acyclic and the coefficients of `N` strictly increase a height on its generators, then every
cycle of `M ⊠ N` is a boundary. -/
theorem ker_le_range_boxTensorDifferential [CharP R 2] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM)
    (hMex : ker dM ≤ range dM) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    ker (N.boxTensorDifferential hι hM) ≤ range (N.boxTensorDifferential hι hM) := by
  intro φ hφ
  obtain ⟨ψ, hψ, hdψ⟩ := exists_boxDifferential_eq hidem hι hM hMex hh
    (Finset.univ.sup h + 1) 0
    (fun x => by rw [zero_add]; exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x)))
    (φ : X → M) φ.property
    (by rw [← coe_boxTensorDifferential_apply hι hM, mem_ker.mp hφ, ZeroMemClass.coe_zero])
    (fun _ hx => absurd hx (Nat.not_lt_zero _))
  exact ⟨⟨ψ, hψ⟩, Subtype.ext (by rw [coe_boxTensorDifferential_apply, hdψ])⟩

end Acyclic

/-! ### Quasi-isomorphism invariance -/

section QuasiIso

variable [CharP R 2] {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'}

/-- The box differential of the mapping cone of `f`, on a row vector `ξ` of pairs, is the mapping
cone of `f ⊠ 1` on the pair of row vectors of components of `ξ`; the signs are invisible in
characteristic two. -/
private theorem boxDifferential_mappingCone_apply (f : M →ₗ[R] M') (ξ : X → M × M') (y : X) :
    N.boxDifferential (mappingCone dM dM' f) ξ y =
      (N.boxDifferential dM (fun x => (ξ x).1) y,
        f (ξ y).1 + N.boxDifferential dM' (fun x => (ξ x).2) y) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [boxDifferential_apply, Pi.add_apply, continuationMap_apply (R := R) N.coeff,
      mappingCone_apply, neg_eq_self_of_charTwo R, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
      Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, add_assoc]

/-- **The box tensor product preserves quasi-isomorphisms.** Let `f : M → M'` be an equivariant
map of differential right modules commuting with the differentials, and suppose that the
coefficients of `N` strictly increase a height on its generators. If `f` induces a bijection on
homology, then so does `f ⊠ 1 : M ⊠ N → M' ⊠ N`. -/
theorem bijective_homologyMap_boxTensorMap (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) (hM : IsUngradedDGRightModule d dM)
    (hM' : IsUngradedDGRightModule d dM') (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hbij : Function.Bijective
      (homologyMap f hM.comp_self_eq_zero hM'.comp_self_eq_zero hfd)) :
    Function.Bijective (homologyMap (N.boxTensorMap f hf)
      (N.boxTensorDifferential_comp_self hι hM) (N.boxTensorDifferential_comp_self hι hM')
      (N.boxTensorMap_comp_boxTensorDifferential hι hM hM' f hf hfd)) := by
  rw [← ker_le_range_mappingCone_iff] at hbij ⊢
  have hC := hM.mappingCone hM' f hf hfd
  have hCex := N.ker_le_range_boxTensorDifferential hidem hι hC hbij hh
  rintro ⟨φ, ψ⟩ hφψ
  simp only [mem_ker, mappingCone_apply, neg_eq_self_of_charTwo R, Prod.mk_eq_zero] at hφψ
  obtain ⟨hφ, hφψ⟩ := hφψ
  -- The pair `(φ, ψ)` is a row vector with entries in the mapping cone of `f`, and a cycle there.
  let χ : N.boxTensor (M × M') := ⟨fun x => ((φ : X → M) x, (ψ : X → M') x),
    mem_boxTensor_iff.mpr fun x => by
      rw [Prod.smul_mk, mem_boxTensor_iff.mp φ.property x, mem_boxTensor_iff.mp ψ.property x]⟩
  obtain ⟨ξ, hξ⟩ := hCex (x := χ) <| mem_ker.mpr <| Subtype.ext <| funext fun y => by
    have h₁ := congrFun (congrArg Subtype.val hφ) y
    have h₂ := congrFun (congrArg Subtype.val hφψ) y
    simp only [coe_boxTensorDifferential_apply, coe_boxTensorMap_apply, Submodule.coe_add,
      Pi.add_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h₁ h₂
    rw [coe_boxTensorDifferential_apply, boxDifferential_mappingCone_apply]
    exact Prod.ext h₁ h₂
  -- Its primitive splits into a primitive of `(φ, ψ)` for the mapping cone of `f ⊠ 1`.
  have hξ' (y : X) := congrFun (congrArg Subtype.val hξ) y
  simp only [coe_boxTensorDifferential_apply, boxDifferential_mappingCone_apply, χ,
    Prod.mk.injEq] at hξ'
  refine ⟨(N.boxTensorMap (LinearMap.fst R M M') (fun _ _ => rfl) ξ,
    N.boxTensorMap (LinearMap.snd R M M') (fun _ _ => rfl) ξ), ?_⟩
  simp only [mappingCone_apply, neg_eq_self_of_charTwo R]
  refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_)) <;>
    simp only [coe_boxTensorDifferential_apply, coe_boxTensorMap_apply, Submodule.coe_add,
      Pi.add_apply]
  · exact (hξ' y).1
  · exact (hξ' y).2

variable [IsScalarTower R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M']

/-- **The tensor product with the induced module preserves quasi-isomorphisms.** Let `f : M → M'`
be an equivariant map of differential right modules commuting with the differentials, and suppose
that the coefficients of `N` strictly increase a height on its generators. If `f` induces a
bijection on homology, then so does `f ⊗ 1 : M ⊗_A (A ⊠ N) → M' ⊗_A (A ⊠ N)`, for the tensor
differentials `dM ⊗ 1 + 1 ⊗ ∂`. -/
theorem bijective_homologyMap_balancedTensorProduct_map (hd : IsUngradedDGAlgebra d)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hM : IsUngradedDGRightModule d dM) (hM' : IsUngradedDGRightModule d dM') (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hbij : Function.Bijective
      (homologyMap f hM.comp_self_eq_zero hM'.comp_self_eq_zero hfd)) :
    Function.Bijective (homologyMap
      (BalancedTensorProduct.map f LinearMap.id hf (fun _ _ => rfl))
      (BalancedTensorProduct.ungradedDifferential_comp_self hM.map_smul
        (inducedDifferential_smul hd hι) hM.map_map
        (N.inducedDifferential_inducedDifferential hd hι))
      (BalancedTensorProduct.ungradedDifferential_comp_self hM'.map_smul
        (inducedDifferential_smul hd hι) hM'.map_map
        (N.inducedDifferential_inducedDifferential hd hι))
      (BalancedTensorProduct.ungradedDifferential_comp_map hM.map_smul
        (inducedDifferential_smul hd hι) hM'.map_smul (inducedDifferential_smul hd hι) f
        LinearMap.id hf (fun _ _ => rfl) hfd.symm rfl).symm) := by
  let e := balancedTensorEquiv N M hidem
  let e' := balancedTensorEquiv N M' hidem
  have he : e.toLinearMap ∘ₗ
      BalancedTensorProduct.ungradedDifferential hM.map_smul (inducedDifferential_smul hd hι) =
        N.boxTensorDifferential hι hM ∘ₗ e.toLinearMap :=
    LinearMap.ext (balancedTensorEquiv_ungradedDifferential hd hidem hι hM)
  have he' : e'.toLinearMap ∘ₗ
      BalancedTensorProduct.ungradedDifferential hM'.map_smul (inducedDifferential_smul hd hι) =
        N.boxTensorDifferential hι hM' ∘ₗ e'.toLinearMap :=
    LinearMap.ext (balancedTensorEquiv_ungradedDifferential hd hidem hι hM')
  -- The identification with the box tensor product is natural in the module.
  have hnat : e'.toLinearMap ∘ₗ BalancedTensorProduct.map f LinearMap.id hf (fun _ _ => rfl) =
      N.boxTensorMap f hf ∘ₗ e.toLinearMap :=
    LinearMap.ext fun z => Subtype.ext (coe_balancedTensorEquiv_map_id_right hidem f hf z)
  have hbe := (e.homologyEquiv (BalancedTensorProduct.ungradedDifferential_comp_self _ _
    hM.map_map (N.inducedDifferential_inducedDifferential hd hι))
    (N.boxTensorDifferential_comp_self hι hM) he).bijective
  have hbe' := (e'.homologyEquiv (BalancedTensorProduct.ungradedDifferential_comp_self _ _
    hM'.map_map (N.inducedDifferential_inducedDifferential hd hι))
    (N.boxTensorDifferential_comp_self hι hM') he').bijective
  rw [LinearEquiv.coe_homologyEquiv] at hbe hbe'
  rw [← hbe'.of_comp_iff']
  -- On homology, `e' ∘ (f ⊗ 1) = (f ⊠ 1) ∘ e`, and the right-hand side is bijective.
  convert (bijective_homologyMap_boxTensorMap hidem hι hM hM' f hf hfd hh hbij).comp hbe using 1
  funext c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp only [Function.comp_apply, homologyMap_mk]
  congr 2
  exact congr($hnat z)

end QuasiIso

end TypeDStructure

end TauCeti
