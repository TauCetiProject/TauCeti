/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
public import TauCeti.LinearAlgebra.Determinant.Dual
public import TauCeti.LinearAlgebra.Dual.Prod
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Determinant lines of dual maps of direct sums

For a linear map `f : M → N` with finite-dimensional kernel and cokernel, the determinant line
`det f = det (ker f) ⊗ (det (coker f))^*` of `f` and that of its dual map `f^* : N^* → M^*` are
identified by `LinearMap.detLineDualMapEquiv`, which exchanges the two factors: `ker f^*` is the
dual of `coker f`, and `coker f^*` the dual of `ker f`. This file proves that this identification is
compatible with the direct sum isomorphism `det (f ⊕ g) ≃ det f ⊗ det g`
(`LinearMap.detLineProdMapEquiv`), up to an explicit sign.

The dual of `f ⊕ g` is `f^* ⊕ g^*` read through `N^* × N'^* ≃ (N × N')^*` and
`M^* × M'^* ≃ (M × M')^*` (`LinearMap.dualMap_prodMap_comp_dualProdDualEquivDual`). The two factors
of `LinearMap.detLineDualMapEquiv` are pairings `det (V^*) ≃ (det V)^*`, and the pairing of a
product is the product of the pairings, with no sign, since the pairing matrix of block families is
block diagonal (`TauCeti.detLineDualEquiv_detLineCongr_detLineProdEquiv`), also after transport to
the duals along compatible identifications
(`TauCeti.detLineDualEquiv_detLineCongr_detLineCongr_detLineProdEquiv`). Hence the kernel and
cokernel factors of the dual of `f ⊕ g` are products of those of `f` and `g`
(`LinearMap.detLineKerDualMapEquiv_prodMap`, `LinearMap.detLineCokerDualMapEquiv_prodMap`), and the
dual isomorphism of `f ⊕ g` is the product of those of `f` and `g` when the determinant lines of
the summands are gathered without sign by `TauCeti.detLineTensorDualProdEquiv`
(`LinearMap.detLineDualMapEquiv_congr_detLineTensorDualProdEquiv`).

The direct sum isomorphism carries the Koszul sign of moving the cokernel factor of the first
summand past the kernel factor of the second: `(-1) ^ (dim (coker f) * dim (ker g))` for `f ⊕ g`,
and `(-1) ^ (dim (coker f^*) * dim (ker g^*)) = (-1) ^ (dim (ker f) * dim (coker g))` for
`f^* ⊕ g^*`. So, read through the direct sum isomorphisms, the dual isomorphism of `f ⊕ g` is the
tensor product of those of `f` and `g` times

`(-1) ^ (dim (coker f) * dim (ker g) + dim (ker f) * dim (coker g))`

(`LinearMap.detLineDualMapEquiv_detLineCongr_detLineProdMapEquiv_symm_tmul`). The sign is trivial
when, for instance, `f` and `g` are both injective or both surjective, and it is `-1` for
`f = 0 : K → 0` and `g = 0 : 0 → K`, where `f` has a kernel and `g` a cokernel of dimension one.

## Main results

* `TauCeti.detLineDualEquiv_detLineCongr_detLineProdEquiv`: the pairing of a product is the product
  of the pairings.
* `TauCeti.detLineDualEquiv_detLineCongr_detLineCongr_detLineProdEquiv`: the same after transport
  to the duals along identifications compatible with the splittings.
* `LinearMap.detLineKerDualMapEquiv_prodMap`, `LinearMap.detLineCokerDualMapEquiv_prodMap`: the
  kernel and cokernel factors of the dual isomorphism of a direct sum.
* `LinearMap.detLineDualMapEquiv_congr_detLineTensorDualProdEquiv`: the dual isomorphism of a direct
  sum is the product of the dual isomorphisms, read through componentwise splittings.
* `LinearMap.detLineDualMapEquiv_detLineCongr_detLineProdMapEquiv_symm_tmul`: the same through the
  direct sum isomorphisms, with its sign.

## References

* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. **118** (2016), 203–268, arXiv:1304.6368 (dualization of
  determinant lines).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

section Pairing

variable {K : Type*} [Field K]

variable {V₁ V₂ W : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup W] [Module K W]

/-- The determinant of the pairing matrix of block families. Pairing the functionals `φ` on `V₁`
followed by `ψ` on `V₂` with the vectors `u` of `V₁` followed by `w` of `V₂`, through
identifications `e` of `V₁ × V₂` with `W` and `σ` of `V₁^* × V₂^*` with `W^*` compatible with the
two pairings, gives a block-diagonal matrix, of determinant `det (φⱼ uᵢ) * det (ψⱼ wᵢ)`. -/
private theorem det_pairing_append {a b a' b' : ℕ} (ha : a' = a) (hb : b' = b)
    (h : a' + b' = a + b) (e : (V₁ × V₂) ≃ₗ[K] W)
    (σ : (Module.Dual K V₁ × Module.Dual K V₂) ≃ₗ[K] Module.Dual K W)
    (hσ : ∀ φ ψ x, σ (φ, ψ) (e x) = φ x.1 + ψ x.2) (φ : Fin a → Module.Dual K V₁)
    (ψ : Fin b → Module.Dual K V₂) (u : Fin a' → V₁) (w : Fin b' → V₂) :
    (Matrix.of fun i j ↦
        (σ ∘ Fin.append (LinearMap.inl K _ _ ∘ φ) (LinearMap.inr K _ _ ∘ ψ)) (Fin.cast h j)
          ((e ∘ Fin.append (LinearMap.inl K V₁ V₂ ∘ u) (LinearMap.inr K V₁ V₂ ∘ w)) i)).det =
      (Matrix.of fun i j ↦ φ (Fin.cast ha j) (u i)).det *
        (Matrix.of fun i j ↦ ψ (Fin.cast hb j) (w i)).det := by
  subst ha hb
  rw [← Matrix.det_fromBlocks_zero₂₁ _ 0, ← Matrix.det_reindex_self finSumFinEquiv]
  congr 1
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [hσ]

/-- **The pairing `det (V^*) ≃ (det V)^*` is multiplicative on products.** Let `e` identify
`V₁ × V₂` with `W` and `σ` identify `V₁^* × V₂^*` with `W^*`, compatibly with the pairings:
`σ (φ, ψ)` takes the value `φ v₁ + ψ v₂` at `e (v₁, v₂)`. Then the functional on `det W` paired with
the image of `b₁ ⊗ b₂ ∈ det (V₁^*) ⊗ det (V₂^*)` is the product of the functionals paired with
`b₁` and with `b₂`: transported along `e`, it takes the value `(b₁ · c₁) (b₂ · c₂)` at the image of
`c₁ ⊗ c₂ ∈ det V₁ ⊗ det V₂`. No sign appears, since the pairing matrix of block families is block
diagonal. -/
theorem detLineDualEquiv_detLineCongr_detLineProdEquiv [FiniteDimensional K V₁]
    [FiniteDimensional K V₂] [FiniteDimensional K W] (e : (V₁ × V₂) ≃ₗ[K] W)
    (σ : (Module.Dual K V₁ × Module.Dual K V₂) ≃ₗ[K] Module.Dual K W)
    (hσ : ∀ φ ψ x, σ (φ, ψ) (e x) = φ x.1 + ψ x.2)
    (b₁ : detLine K (Module.Dual K V₁)) (b₂ : detLine K (Module.Dual K V₂)) :
    detLineDualEquiv K W (σ.detLineCongr (detLineProdEquiv K _ _ (b₁ ⊗ₜ b₂))) =
      e.detLineCongr.symm.dualMap
        (detLineDualProdEquiv K V₁ V₂ (detLineDualEquiv K V₁ b₁ ⊗ₜ detLineDualEquiv K V₂ b₂)) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨t, rfl⟩ := (detLineProdEquiv K V₁ V₂ ≪≫ₗ e.detLineCongr).surjective z
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c₁ c₂ =>
    obtain ⟨r₁, rfl⟩ := (Module.finBasis K (Module.Dual K V₁)).exists_smul_ιMulti_eq b₁
    obtain ⟨r₂, rfl⟩ := (Module.finBasis K (Module.Dual K V₂)).exists_smul_ιMulti_eq b₂
    obtain ⟨s₁, rfl⟩ := (Module.finBasis K V₁).exists_smul_ιMulti_eq c₁
    obtain ⟨s₂, rfl⟩ := (Module.finBasis K V₂).exists_smul_ιMulti_eq c₂
    simp only [← smul_tmul', tmul_smul, LinearEquiv.map_smul, LinearMap.map_smul,
      LinearMap.smul_apply, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
      LinearEquiv.symm_apply_apply, detLineDualProdEquiv_tmul_apply,
      smul_eq_mul]
    rw [detLineDualEquiv_apply_of_coe_eq_ιMulti
        (by rw [← e.finrank_eq, Module.finrank_prod]) (by simp)
        (LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti σ (coe_detLineProdEquiv_tmul _ _))
        (LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti e (coe_detLineProdEquiv_tmul _ _)),
      det_pairing_append (Module.dual_finrank_eq K V₁).symm (Module.dual_finrank_eq K V₂).symm _
        e σ hσ, detLineDualEquiv_ιMulti_ιMulti, detLineDualEquiv_ιMulti_ιMulti]

variable {A₁ A₂ A : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
  [AddCommGroup A] [Module K A]

/-- **Transport to a dual and pairing is multiplicative on products.** Let `e₁ : A₁ ≃ V₁^*`,
`e₂ : A₂ ≃ V₂^*` and `e : A ≃ W^*` be compatible with splittings `κ : A₁ × A₂ ≃ A` and
`eV : V₁ × V₂ ≃ W`: `e (κ (a₁, a₂))` takes the value `e₁ a₁ v₁ + e₂ a₂ v₂` at `eV (v₁, v₂)`. Then
transporting the image of `b₁ ⊗ b₂ ∈ det A₁ ⊗ det A₂` along `e` and pairing it with `det W` gives
the product of the functionals obtained from `b₁` along `e₁` and from `b₂` along `e₂`, transported
along `eV`. This is `TauCeti.detLineDualEquiv_detLineCongr_detLineProdEquiv` read through
`e₁`, `e₂` and `e`. -/
theorem detLineDualEquiv_detLineCongr_detLineCongr_detLineProdEquiv [FiniteDimensional K V₁]
    [FiniteDimensional K V₂] [FiniteDimensional K W] [FiniteDimensional K A₁]
    [FiniteDimensional K A₂] (e₁ : A₁ ≃ₗ[K] Module.Dual K V₁)
    (e₂ : A₂ ≃ₗ[K] Module.Dual K V₂) (e : A ≃ₗ[K] Module.Dual K W) (κ : (A₁ × A₂) ≃ₗ[K] A)
    (eV : (V₁ × V₂) ≃ₗ[K] W) (he : ∀ x v, e (κ x) (eV v) = e₁ x.1 v.1 + e₂ x.2 v.2)
    (b₁ : detLine K A₁) (b₂ : detLine K A₂) :
    detLineDualEquiv K W (e.detLineCongr (κ.detLineCongr (detLineProdEquiv K _ _ (b₁ ⊗ₜ b₂)))) =
      eV.detLineCongr.symm.dualMap (detLineDualProdEquiv K V₁ V₂
        (detLineDualEquiv K V₁ (e₁.detLineCongr b₁) ⊗ₜ
          detLineDualEquiv K V₂ (e₂.detLineCongr b₂))) := by
  let σ := (Module.dualProdDualEquivDual K _ _).trans eV.symm.dualMap
  have hσ : ∀ φ ψ v, σ (φ, ψ) (eV v) = φ v.1 + ψ v.2 := fun φ ψ v ↦ by
    simp [σ, LinearEquiv.dualMap_apply]
  -- Read through the splittings, `e` is the product of `e₁` and `e₂`.
  have h : κ.trans e = (e₁.prodCongr e₂).trans σ := by
    refine LinearEquiv.ext fun x ↦ LinearMap.ext fun w ↦ ?_
    obtain ⟨v, rfl⟩ := eV.surjective w
    rw [LinearEquiv.trans_apply, he, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, hσ]
  rw [← LinearEquiv.trans_apply (e₂₃ := e.detLineCongr), ← LinearEquiv.detLineCongr_trans, h,
    LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply]
  have hP := detLineCongr_prodCongr_detLineProdEquiv e₁ e₂ (b₁ ⊗ₜ b₂)
  rw [congr_tmul] at hP
  rw [hP, detLineDualEquiv_detLineCongr_detLineProdEquiv eV σ hσ]

end Pairing

end TauCeti

namespace LinearMap

open TauCeti

variable {K : Type*} [Field K] {M N M' N' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  (f : M →ₗ[K] N) (g : M' →ₗ[K] N')

/-- **The kernel factor of the dual of a direct sum.** Let `κ` identify `ker f^* × ker g^*` with
`ker (f ⊕ g)^*` by `(φ, ψ) ↦ φ.coprod ψ`, and `eD` identify `coker f × coker g` with
`coker (f ⊕ g)` componentwise. Then `LinearMap.detLineKerDualMapEquiv` of `f ⊕ g` sends the image
of `a₁ ⊗ a₂` to the product of the functionals `LinearMap.detLineKerDualMapEquiv f a₁` and
`LinearMap.detLineKerDualMapEquiv g a₂` on the cokernel lines, transported along `eD`. -/
theorem detLineKerDualMapEquiv_prodMap [FiniteDimensional K (N ⧸ range f)]
    [FiniteDimensional K (N' ⧸ range g)]
    (κ : (ker f.dualMap × ker g.dualMap) ≃ₗ[K] ker (f.prodMap g).dualMap)
    (hκ : ∀ x, (κ x : Module.Dual K (N × N')) = (x.1 : Module.Dual K N).coprod x.2)
    (eD : ((N ⧸ range f) × (N' ⧸ range g)) ≃ₗ[K] (N × N') ⧸ range (f.prodMap g))
    (heD : ∀ y y', eD ((range f).mkQ y, (range g).mkQ y') = (range (f.prodMap g)).mkQ (y, y'))
    (a₁ : TauCeti.detLine K (ker f.dualMap)) (a₂ : TauCeti.detLine K (ker g.dualMap)) :
    (f.prodMap g).detLineKerDualMapEquiv (κ.detLineCongr (detLineProdEquiv K _ _ (a₁ ⊗ₜ a₂))) =
      eD.detLineCongr.symm.dualMap (detLineDualProdEquiv K _ _
        (f.detLineKerDualMapEquiv a₁ ⊗ₜ g.detLineKerDualMapEquiv a₂)) := by
  rw [detLineKerDualMapEquiv_apply, detLineKerDualMapEquiv_apply, detLineKerDualMapEquiv_apply]
  -- The kernel types are named so that their submodule instances are found before `κ` is checked.
  refine detLineDualEquiv_detLineCongr_detLineCongr_detLineProdEquiv (A₁ := ker f.dualMap)
    (A₂ := ker g.dualMap) (A := ker (f.prodMap g).dualMap) _ _ _ κ eD (fun x v ↦ ?_) _ _
  induction v using Prod.rec with | mk y y' => ?_
  induction y using Submodule.Quotient.induction_on with | H n => ?_
  induction y' using Submodule.Quotient.induction_on with | H n' => ?_
  have hn := heD n n'
  simp only [Submodule.mkQ_apply] at hn
  simp [hn, hκ]

/-- **The cokernel factor of the dual of a direct sum.** Let `δ` identify
`coker f^* × coker g^*` with `coker (f ⊕ g)^*` by `([θ], [θ']) ↦ [θ.coprod θ']`, and `eA` identify
`ker f × ker g` with `ker (f ⊕ g)` componentwise. Then `LinearMap.detLineCokerDualMapEquiv` of
`f ⊕ g` sends the image of `z₁ ⊗ z₂` to the product of the functionals
`LinearMap.detLineCokerDualMapEquiv f z₁` and `LinearMap.detLineCokerDualMapEquiv g z₂` on the
kernel lines, transported along `eA`. -/
theorem detLineCokerDualMapEquiv_prodMap [FiniteDimensional K (ker f)]
    [FiniteDimensional K (ker g)]
    (δ : ((Module.Dual K M ⧸ range f.dualMap) × (Module.Dual K M' ⧸ range g.dualMap)) ≃ₗ[K]
      Module.Dual K (M × M') ⧸ range (f.prodMap g).dualMap)
    (hδ : ∀ θ θ', δ ((range f.dualMap).mkQ θ, (range g.dualMap).mkQ θ') =
      (range (f.prodMap g).dualMap).mkQ (θ.coprod θ'))
    (eA : (ker f × ker g) ≃ₗ[K] ker (f.prodMap g))
    (heA : ∀ x, (eA x : M × M') = ((x.1 : M), (x.2 : M')))
    (z₁ : TauCeti.detLine K (Module.Dual K M ⧸ range f.dualMap))
    (z₂ : TauCeti.detLine K (Module.Dual K M' ⧸ range g.dualMap)) :
    (f.prodMap g).detLineCokerDualMapEquiv (δ.detLineCongr (detLineProdEquiv K _ _ (z₁ ⊗ₜ z₂))) =
      eA.detLineCongr.symm.dualMap (detLineDualProdEquiv K _ _
        (f.detLineCokerDualMapEquiv z₁ ⊗ₜ g.detLineCokerDualMapEquiv z₂)) := by
  rw [detLineCokerDualMapEquiv_apply, detLineCokerDualMapEquiv_apply,
    detLineCokerDualMapEquiv_apply]
  -- The cokernel types are named so that their instances are found before `δ` is checked.
  refine detLineDualEquiv_detLineCongr_detLineCongr_detLineProdEquiv
    (A₁ := Module.Dual K M ⧸ range f.dualMap) (A₂ := Module.Dual K M' ⧸ range g.dualMap)
    (A := Module.Dual K (M × M') ⧸ range (f.prodMap g).dualMap) _ _ _ δ eA (fun x u ↦ ?_) _ _
  induction x using Prod.rec with | mk a b => ?_
  induction a using Submodule.Quotient.induction_on with | H θ => ?_
  induction b using Submodule.Quotient.induction_on with | H θ' => ?_
  have hθ := hδ θ θ'
  simp only [Submodule.mkQ_apply] at hθ
  simp [hθ, heA]

/-- Transport along `N^* × N'^* ≃ (N × N')^*` and `M^* × M'^* ≃ (M × M')^*`, after the
componentwise splittings of the kernel and cokernel of `f^* ⊕ g^*`, is the transport along
`kerDualMapProdMapEquiv` and `cokerDualMapProdMapEquiv`. -/
private theorem detLineCongr_congr_kerProdMapEquiv_symm
    (w : TauCeti.detLine K (ker f.dualMap × ker g.dualMap) ⊗[K]
      Module.Dual K (TauCeti.detLine K
        ((Module.Dual K M ⧸ range f.dualMap) × (Module.Dual K M' ⧸ range g.dualMap)))) :
    (f.dualMap.prodMap g.dualMap).detLineCongr (Module.dualProdDualEquivDual K N N')
        (Module.dualProdDualEquivDual K M M') (dualMap_prodMap_comp_dualProdDualEquivDual f g)
        (TensorProduct.congr (kerProdMapEquiv f.dualMap g.dualMap).symm.detLineCongr
          (cokerProdMapEquiv f.dualMap g.dualMap).symm.detLineCongr.symm.dualMap w) =
      TensorProduct.congr (kerDualMapProdMapEquiv f g).detLineCongr
        (cokerDualMapProdMapEquiv f g).detLineCongr.symm.dualMap w := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [LinearEquiv.map_add, hw, hw']
  | tmul x φ =>
    rw [congr_tmul, detLineCongr_tmul, congr_tmul, kerDualMapProdMapEquiv_eq,
      cokerDualMapProdMapEquiv_eq]
    congr 1
    · -- The kernel types carry their submodule instances, so the composite is matched up to
      -- instances.
      exact (DFunLike.congr_fun (LinearEquiv.detLineCongr_trans
        (V := ker f.dualMap × ker g.dualMap) (W := ker (f.dualMap.prodMap g.dualMap))
        (U := ker (f.prodMap g).dualMap) _ _) x).symm
    · refine LinearMap.ext fun t ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.dualMap_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.detLineCongr_trans, LinearEquiv.trans_symm, LinearEquiv.trans_apply]

variable [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)]

/-- **The dual isomorphism of a direct sum is the product of the dual isomorphisms**, read through
componentwise splittings and with no sign. Gather `y₁ ∈ det f^*` and `y₂ ∈ det g^*` into
`det (ker f^* × ker g^*) ⊗ (det (coker f^* × coker g^*))^*` by
`TauCeti.detLineTensorDualProdEquiv`, and transport the result along the identifications `κ` and
`δ` of these spaces with the kernel and cokernel of `(f ⊕ g)^*`. Then
`LinearMap.detLineDualMapEquiv` of `f ⊕ g` sends it to the gathering of
`LinearMap.detLineDualMapEquiv f y₁` and `LinearMap.detLineDualMapEquiv g y₂`, transported along
componentwise identifications `eA` and `eD` of the kernel and cokernel of `f ⊕ g`. -/
theorem detLineDualMapEquiv_congr_detLineTensorDualProdEquiv
    (κ : (ker f.dualMap × ker g.dualMap) ≃ₗ[K] ker (f.prodMap g).dualMap)
    (hκ : ∀ x, (κ x : Module.Dual K (N × N')) = (x.1 : Module.Dual K N).coprod x.2)
    (δ : ((Module.Dual K M ⧸ range f.dualMap) × (Module.Dual K M' ⧸ range g.dualMap)) ≃ₗ[K]
      Module.Dual K (M × M') ⧸ range (f.prodMap g).dualMap)
    (hδ : ∀ θ θ', δ ((range f.dualMap).mkQ θ, (range g.dualMap).mkQ θ') =
      (range (f.prodMap g).dualMap).mkQ (θ.coprod θ'))
    (eA : (ker f × ker g) ≃ₗ[K] ker (f.prodMap g))
    (heA : ∀ x, (eA x : M × M') = ((x.1 : M), (x.2 : M')))
    (eD : ((N ⧸ range f) × (N' ⧸ range g)) ≃ₗ[K] (N × N') ⧸ range (f.prodMap g))
    (heD : ∀ y y', eD ((range f).mkQ y, (range g).mkQ y') = (range (f.prodMap g)).mkQ (y, y'))
    (y₁ : f.dualMap.detLine) (y₂ : g.dualMap.detLine) :
    (f.prodMap g).detLineDualMapEquiv (TensorProduct.congr κ.detLineCongr
        δ.detLineCongr.symm.dualMap (detLineTensorDualProdEquiv K _ _ _ _ (y₁ ⊗ₜ y₂))) =
      TensorProduct.congr eA.detLineCongr eD.detLineCongr.symm.dualMap
        (detLineTensorDualProdEquiv K _ _ _ _
          (f.detLineDualMapEquiv y₁ ⊗ₜ g.detLineDualMapEquiv y₂)) := by
  induction y₁ using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_tmul, LinearEquiv.map_add, hx, hx']
  | tmul a₁ β₁ =>
    induction y₂ using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [tmul_add, LinearEquiv.map_add, hx, hx']
    | tmul a₂ β₂ =>
      simp only [detLineTensorDualProdEquiv_tmul, congr_tmul, detLineDualMapEquiv_tmul]
      congr 1
      · -- The kernel factor is determined by its pairings with the functionals on its line, all
        -- of the form `detLineCokerDualMapEquiv z` for `z` in the cokernel line of `(f ⊕ g)^*`.
        rw [LinearEquiv.symm_apply_eq]
        refine LinearMap.ext fun ψ ↦ ?_
        obtain ⟨z, rfl⟩ := (f.prodMap g).detLineCokerDualMapEquiv.surjective ψ
        obtain ⟨t, rfl⟩ := (detLineProdEquiv K _ _ ≪≫ₗ δ.detLineCongr).surjective z
        induction t using TensorProduct.inductionOn with
        | add t t' ht ht' => simp only [LinearEquiv.map_add, LinearMap.map_add, ht, ht']
        | tmul z₁ z₂ =>
          rw [LinearEquiv.trans_apply, Module.evalEquiv_apply, Dual.eval_apply,
            LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
            detLineCokerDualMapEquiv_prodMap f g δ hδ eA heA]
          simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
            detLineDualProdEquiv_tmul_apply, Module.apply_evalEquiv_symm_apply]
      · exact detLineKerDualMapEquiv_prodMap f g κ hκ eD heD a₁ a₂

/-- **The dual isomorphism of determinant lines and direct sums.** Through the direct sum
isomorphisms `det (f^* ⊕ g^*) ≃ det f^* ⊗ det g^*` and `det (f ⊕ g) ≃ det f ⊗ det g`
(`LinearMap.detLineProdMapEquiv`), and the transport of determinant lines along
`N^* × N'^* ≃ (N × N')^*` and `M^* × M'^* ≃ (M × M')^*` which carries `f^* ⊕ g^*` to `(f ⊕ g)^*`,
the dual isomorphism `det (f ⊕ g)^* ≃ det (f ⊕ g)` (`LinearMap.detLineDualMapEquiv`) is the tensor
product of the dual isomorphisms of `f` and `g`, up to the sign
`(-1) ^ (dim (coker f) * dim (ker g) + dim (ker f) * dim (coker g))`. The two direct sum
isomorphisms carry the Koszul signs `(-1) ^ (dim (coker f) * dim (ker g))` and
`(-1) ^ (dim (coker f^*) * dim (ker g^*)) = (-1) ^ (dim (ker f) * dim (coker g))`, while the dual
isomorphisms of the summands and of the direct sum are compatible with no sign
(`LinearMap.detLineDualMapEquiv_congr_detLineTensorDualProdEquiv`). -/
theorem detLineDualMapEquiv_detLineCongr_detLineProdMapEquiv_symm_tmul (y₁ : f.dualMap.detLine)
    (y₂ : g.dualMap.detLine) :
    (f.prodMap g).detLineDualMapEquiv ((f.dualMap.prodMap g.dualMap).detLineCongr
        (Module.dualProdDualEquivDual K N N') (Module.dualProdDualEquivDual K M M')
        (dualMap_prodMap_comp_dualProdDualEquivDual f g)
        ((detLineProdMapEquiv f.dualMap g.dualMap).symm (y₁ ⊗ₜ y₂))) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g) +
          finrank K (ker f) * finrank K (N' ⧸ range g)) •
        (detLineProdMapEquiv f g).symm (f.detLineDualMapEquiv y₁ ⊗ₜ g.detLineDualMapEquiv y₂) := by
  have heA' : ∀ x, ((kerProdMapEquiv f.dualMap g.dualMap).symm x :
      Module.Dual K N × Module.Dual K N') = ((x.1 : Module.Dual K N), (x.2 : Module.Dual K N')) :=
    coe_kerProdMapEquiv_symm_apply _ _
  have heD' : ∀ θ θ', (cokerProdMapEquiv f.dualMap g.dualMap).symm
      ((range f.dualMap).mkQ θ, (range g.dualMap).mkQ θ') =
        (range (f.dualMap.prodMap g.dualMap)).mkQ (θ, θ') := fun _ _ ↦
    cokerProdMapEquiv_symm_mk _ _ _ _
  have heA : ∀ x, ((kerProdMapEquiv f g).symm x : M × M') = ((x.1 : M), (x.2 : M')) :=
    coe_kerProdMapEquiv_symm_apply _ _
  have heD : ∀ y y', (cokerProdMapEquiv f g).symm ((range f).mkQ y, (range g).mkQ y') =
      (range (f.prodMap g)).mkQ (y, y') := fun _ _ ↦ cokerProdMapEquiv_symm_mk _ _ _ _
  have hs : (-1 : K) ^ (finrank K (Module.Dual K M ⧸ range f.dualMap) *
      finrank K (ker g.dualMap)) = (-1) ^ (finrank K (ker f) * finrank K (N' ⧸ range g)) := by
    rw [finrank_quotient_range_dualMap, finrank_ker_dualMap_eq_finrank_quotient_range]
  rw [detLineProdMapEquiv_symm_tmul f.dualMap g.dualMap _ heA' _ heD',
    detLineProdMapEquiv_symm_tmul f g _ heA _ heD, LinearEquiv.map_smul,
    detLineCongr_congr_kerProdMapEquiv_symm, LinearEquiv.map_smul,
    detLineDualMapEquiv_congr_detLineTensorDualProdEquiv f g _ (coe_kerDualMapProdMapEquiv f g)
      _ (cokerDualMapProdMapEquiv_mk f g) _ heA _ heD, hs, smul_smul, ← pow_add]
  -- The two Koszul signs of `(-1) ^ (dim (coker f) * dim (ker g))` cancel.
  congr 1
  rw [show finrank K (N ⧸ range f) * finrank K (ker g) +
      finrank K (ker f) * finrank K (N' ⧸ range g) + finrank K (N ⧸ range f) * finrank K (ker g) =
      finrank K (ker f) * finrank K (N' ⧸ range g) +
        2 * (finrank K (N ⧸ range f) * finrank K (ker g)) by ring, pow_add,
    (even_two_mul _).neg_one_pow, mul_one]

end LinearMap
