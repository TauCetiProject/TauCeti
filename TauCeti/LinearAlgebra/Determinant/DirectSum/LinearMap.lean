/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
public import TauCeti.LinearAlgebra.LinearMap.Comp
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Dual
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Determinant lines of direct sums of linear maps

For linear maps `f : M → N` and `g : M' → N'` with finite-dimensional kernels and cokernels, the
kernel and cokernel of the direct sum `f.prodMap g` are the products of those of `f` and `g`.
This gives the **direct sum isomorphism of determinant lines**
`det (f ⊕ g) ≃ det f ⊗ det g` (`LinearMap.detLineProdMapEquiv`), where
`det f = det (ker f) ⊗ (det (coker f))^*`. Rearranging
`(det (ker f) ⊗ det (ker g)) ⊗ ((det (coker f))^* ⊗ (det (coker g))^*)` into
`(det (ker f) ⊗ (det (coker f))^*) ⊗ (det (ker g) ⊗ (det (coker g))^*)` moves the factor
`(det (coker f))^*` past `det (ker g)`, so the isomorphism carries the Koszul sign
`(-1) ^ (dim (coker f) * dim (ker g))`. With this sign, exchanging the two summands multiplies
the isomorphism by `(-1) ^ (ind f * ind g)`, where `ind = dim ker - dim coker`
(`LinearMap.detLineProdMapEquiv_detLineCongr_prodComm`), while reassociating three summands
involves no sign (`LinearMap.detLineProdMapEquiv_detLineCongr_prodAssoc`): the two ways of
splitting `det ((f ⊕ g) ⊕ k)` and `det (f ⊕ (g ⊕ k))` into `det f ⊗ det g ⊗ det k` agree. This is
the direct-sum law through which orientations of the determinant lines of Fredholm operators, and
so of moduli spaces cut out by them, are compared for split operators; associativity makes the
comparison for a split into finitely many summands independent of the bracketing.

The direct sum isomorphism is natural: for commuting squares of isomorphisms `(e₁, e₂)` from `f`
to `f'` and `(e₁', e₂')` from `g` to `g'`, transporting `det (f ⊕ g)` along `(e₁ × e₁', e₂ × e₂')`
is the tensor product of the transports of `det f` and `det g`, with no sign
(`LinearMap.detLineProdMapEquiv_detLineCongr_prodCongr`). So a symmetry acting separately on
the summands of a split operator acts on its determinant line by the product of its actions on
the determinant lines of the summands.

For bijective maps all kernels and cokernels vanish and the Koszul sign is `1`: the direct sum
isomorphism sends the generator of `det (f ⊕ g)` given by bijectivity
(`LinearMap.detLineEquivOfBijective`) to the tensor product of the generators of `det f` and
`det g` (`LinearMap.detLineProdMapEquiv_detLineEquivOfBijective_symm_one`), so the trivializations
given by bijectivity multiply
(`LinearMap.detLineEquivOfBijective_detLineProdMapEquiv_symm_tmul`).

## Main declarations

* `LinearMap.detLineProdMapEquiv`: `det (f.prodMap g) ≃ det f ⊗ det g`, with its value
  `LinearMap.detLineProdMapEquiv_tmul`.
* `LinearMap.detLineProdMapEquiv_detLineCongr_prodComm`: exchanging the summands costs
  `(-1) ^ (ind f * ind g)`.
* `LinearMap.detLineProdMapEquiv_congr_detLineTensorDualProdEquiv`,
  `LinearMap.detLineProdMapEquiv_symm_tmul`: the direct sum isomorphism undoes
  `TauCeti.detLineTensorDualProdEquiv`, read through the splittings of kernel and cokernel, up to
  `(-1) ^ (dim (coker f) * dim (ker g))`.
* `LinearMap.detLineProdMapEquiv_detLineCongr_prodAssoc`: reassociating three summands involves no
  sign.
* `LinearMap.detLineProdMapEquiv_detLineCongr_prodCongr`: naturality under products of commuting
  squares.
* `LinearMap.detLineProdMapEquiv_detLineCongrOfEq`,
  `LinearMap.detLineCongrOfEq_neg_one_pow_smul_detLineProdMapEquiv_symm_tmul`: compatibility with
  the identifications of the determinant lines of equal maps.
* `LinearMap.detLineEquivOfBijective_detLineProdMapEquiv_symm_tmul`: for bijective maps the
  trivializations given by bijectivity multiply.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, [arXiv:1304.6368](https://arxiv.org/abs/1304.6368) (the canonical
  isomorphisms of determinant lines and their sign conventions).
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

open TauCeti

variable {K : Type*} [Field K]

/-- Associativity of `TauCeti.detLineProdEquiv` transported along splittings `X ≃ U × V`,
`X' ≃ V × W`, `Y ≃ X × W` and `Z ≃ U × X'`, for an isomorphism `e : Y ≃ Z` compatible with
them. -/
private theorem detLineCongr_detLineProdEquiv_assoc_of_equiv {U V W X X' Y Z : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup X] [Module K X] [AddCommGroup X'] [Module K X'] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K X] [FiniteDimensional K X']
    (κ₁ : X ≃ₗ[K] U × V) (κ₂ : X' ≃ₗ[K] V × W) (κ₃ : Y ≃ₗ[K] X × W) (κ₄ : Z ≃ₗ[K] U × X')
    (e : Y ≃ₗ[K] Z)
    (he : ∀ u v w, e (κ₃.symm (κ₁.symm (u, v), w)) = κ₄.symm (u, κ₂.symm (v, w)))
    (t : (TauCeti.detLine K U ⊗[K] TauCeti.detLine K V) ⊗[K] TauCeti.detLine K W) :
    e.detLineCongr (κ₃.symm.detLineCongr (detLineProdEquiv K X W
        (((detLineProdEquiv K U V).trans κ₁.symm.detLineCongr).toLinearMap.rTensor _ t))) =
      κ₄.symm.detLineCongr (detLineProdEquiv K U X'
        (((detLineProdEquiv K V W).trans κ₂.symm.detLineCongr).toLinearMap.lTensor _
          (TensorProduct.assoc K _ _ _ t))) := by
  have h : (LinearEquiv.prodAssoc K U V W).symm.trans ((κ₁.symm.prodCongr (.refl K W)).trans
      (κ₃.symm.trans e)) = ((LinearEquiv.refl K U).prodCongr κ₂.symm).trans κ₄.symm := by
    ext ⟨u, v, w⟩ : 1
    exact he u v w
  -- Move `κ₁` and `κ₂` out of the tensor products by naturality, then reassociate.
  have hX (s : TauCeti.detLine K (U × V) ⊗[K] TauCeti.detLine K W) :
      detLineProdEquiv K X W (κ₁.symm.detLineCongr.toLinearMap.rTensor _ s) =
        (κ₁.symm.prodCongr (.refl K W)).detLineCongr (detLineProdEquiv K _ W s) := by
    rw [detLineCongr_prodCongr_detLineProdEquiv, LinearEquiv.detLineCongr_refl,
      ← LinearEquiv.rTensor, ← LinearEquiv.coe_rTensor, LinearEquiv.coe_toLinearMap]
  have hX' (s : TauCeti.detLine K U ⊗[K] TauCeti.detLine K (V × W)) :
      detLineProdEquiv K U X' (κ₂.symm.detLineCongr.toLinearMap.lTensor _ s) =
        ((LinearEquiv.refl K U).prodCongr κ₂.symm).detLineCongr (detLineProdEquiv K U _ s) := by
    rw [detLineCongr_prodCongr_detLineProdEquiv, LinearEquiv.detLineCongr_refl,
      ← LinearEquiv.lTensor, ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.rTensor_comp_apply,
    LinearMap.lTensor_comp_apply, hX, hX', ← detLineCongr_prodAssoc_detLineProdEquiv]
  simpa only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply,
    ← LinearEquiv.detLineCongr_symm, LinearEquiv.symm_apply_apply] using
    congr($(congrArg LinearEquiv.detLineCongr h)
      ((LinearEquiv.prodAssoc K U V W).detLineCongr (detLineProdEquiv K (U × V) W
        ((detLineProdEquiv K U V).toLinearMap.rTensor _ t))))

variable {M N M' N' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  (f : M →ₗ[K] N) (g : M' →ₗ[K] N')

variable {M'' N'' : Type*} [AddCommGroup M''] [Module K M''] [AddCommGroup N''] [Module K N'']
  (k : M'' →ₗ[K] N'')

section Kernel

variable [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)]

/-- The determinant line of the kernel of `f.prodMap g` is `det (ker f) ⊗ det (ker g)`, through
`ker (f.prodMap g) = ker f × ker g`. -/
private def detLineKerProdMap :
    TauCeti.detLine K (ker (f.prodMap g)) ≃ₗ[K]
      TauCeti.detLine K (ker f) ⊗[K] TauCeti.detLine K (ker g) :=
  (kerProdMapEquiv f g).detLineCongr.trans (detLineProdEquiv K _ _).symm

/-- `detLineKerProdMap` sends the wedge product of the vectors `(uᵢ, 0)` followed by the vectors
`(0, wⱼ)` to `(u₁ ∧ ⋯ ∧ uₐ) ⊗ (w₁ ∧ ⋯ ∧ w_b)`. -/
private theorem detLineKerProdMap_apply (u : Fin (finrank K (ker f)) → ker f)
    (w : Fin (finrank K (ker g)) → ker g) {β : TauCeti.detLine K (ker (f.prodMap g))}
    (hβ : (β : ExteriorAlgebra K (ker (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
      (Fin.append (fun i ↦ ⟨(u i, 0), by simp⟩) fun j ↦ ⟨(0, w j), by simp⟩)) :
    detLineKerProdMap f g β = exteriorPower.ιMulti K _ u ⊗ₜ exteriorPower.ιMulti K _ w := by
  rw [detLineKerProdMap, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ hβ, coe_detLineProdEquiv_tmul]
  congr 1
  funext i
  induction i using Fin.addCases <;> ext <;> simp

/-- Exchanging the summands of the kernel: if `e : ker (f.prodMap g) ≃ ker (g.prodMap f)` swaps the
two components, the kernel factors are exchanged with the sign `(-1) ^ (dim ker f * dim ker g)`. -/
private theorem detLineKerProdMap_detLineCongr (e : ker (f.prodMap g) ≃ₗ[K] ker (g.prodMap f))
    (he : ∀ x, (e x : M' × M) = (x : M × M').swap) (β : TauCeti.detLine K (ker (f.prodMap g))) :
    detLineKerProdMap g f (e.detLineCongr β) =
      (-1 : K) ^ (finrank K (ker f) * finrank K (ker g)) •
        TensorProduct.comm K _ _ (detLineKerProdMap f g β) := by
  obtain ⟨t, rfl⟩ := (detLineKerProdMap f g).symm.surjective β
  -- Unfold both kernel isomorphisms and cancel the inverses.
  rw [LinearEquiv.apply_symm_apply]
  simp only [detLineKerProdMap, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.detLineCongr_symm, LinearEquiv.symm_apply_eq]
  -- Read through the kernel splittings, the exchange `e` is the swap of `ker f × ker g`.
  have hswap : (kerProdMapEquiv f g).symm.trans (e.trans (kerProdMapEquiv g f)) =
      LinearEquiv.prodComm K (ker f) (ker g) := by
    ext x <;> simp [he]
  rw [map_smul, ← detLineCongr_prodComm_detLineProdEquiv, ← hswap]
  simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply]

variable [FiniteDimensional K (ker k)]

/-- Reassociating the kernel of a triple direct sum: if
`e : ker ((f.prodMap g).prodMap k) ≃ ker (f.prodMap (g.prodMap k))` is the associator, the inverses
of the kernel isomorphisms are compatible with the associator of the tensor products. -/
private theorem detLineCongr_detLineKerProdMap_symm_assoc
    (e : ker ((f.prodMap g).prodMap k) ≃ₗ[K] ker (f.prodMap (g.prodMap k)))
    (he : ∀ x, (e x : M × M' × M'') = LinearEquiv.prodAssoc K M M' M'' x)
    (s : (TauCeti.detLine K (ker f) ⊗[K] TauCeti.detLine K (ker g)) ⊗[K]
      TauCeti.detLine K (ker k)) :
    e.detLineCongr ((detLineKerProdMap (f.prodMap g) k).symm
        ((detLineKerProdMap f g).symm.toLinearMap.rTensor _ s)) =
      (detLineKerProdMap f (g.prodMap k)).symm
        ((detLineKerProdMap g k).symm.toLinearMap.lTensor _ (TensorProduct.assoc K _ _ _ s)) := by
  simp only [detLineKerProdMap, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.detLineCongr_symm, LinearEquiv.trans_apply]
  exact detLineCongr_detLineProdEquiv_assoc_of_equiv _ _ _ _ e
    (fun _ _ _ ↦ Subtype.ext (by simp [he])) s

/-- The kernel isomorphisms of a triple direct sum are compatible with the associators. -/
private theorem assoc_rTensor_detLineKerProdMap
    (e : ker ((f.prodMap g).prodMap k) ≃ₗ[K] ker (f.prodMap (g.prodMap k)))
    (he : ∀ x, (e x : M × M' × M'') = LinearEquiv.prodAssoc K M M' M'' x)
    (β : TauCeti.detLine K (ker ((f.prodMap g).prodMap k))) :
    TensorProduct.assoc K _ _ _ ((detLineKerProdMap f g).toLinearMap.rTensor _
        (detLineKerProdMap (f.prodMap g) k β)) =
      (detLineKerProdMap g k).toLinearMap.lTensor _
        (detLineKerProdMap f (g.prodMap k) (e.detLineCongr β)) := by
  have h := detLineCongr_detLineKerProdMap_symm_assoc f g k e he
    ((detLineKerProdMap f g).toLinearMap.rTensor _ (detLineKerProdMap (f.prodMap g) k β))
  rw [← LinearMap.rTensor_comp_apply, LinearEquiv.symm_comp, LinearMap.rTensor_id,
    LinearMap.id_apply, LinearEquiv.symm_apply_apply] at h
  simp only [h, LinearEquiv.apply_symm_apply, ← LinearMap.lTensor_comp_apply, LinearEquiv.comp_symm,
    LinearMap.lTensor_id, LinearMap.id_apply]

end Kernel

section Cokernel

variable [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)]

/-- The determinant line of the cokernel of `f.prodMap g` is `det (coker f) ⊗ det (coker g)`,
through `coker (f.prodMap g) = coker f × coker g`. -/
private def detLineCokerProdMap :
    TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g) ≃ₗ[K]
      TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g)) :=
  (detLineProdEquiv K _ _).trans (cokerProdMapEquiv f g).detLineCongr.symm

/-- `detLineCokerProdMap` sends `[y₁] ∧ ⋯ ∧ [yₐ] ⊗ [y'₁] ∧ ⋯ ∧ [y'_b]` to the wedge product of the
classes of `(yᵢ, 0)` followed by those of `(0, y'ⱼ)`. -/
private theorem coe_detLineCokerProdMap_tmul (y : Fin (finrank K (N ⧸ range f)) → N)
    (y' : Fin (finrank K (N' ⧸ range g)) → N') :
    (detLineCokerProdMap f g (exteriorPower.ιMulti K _ ((range f).mkQ ∘ y) ⊗ₜ
        exteriorPower.ιMulti K _ ((range g).mkQ ∘ y')) :
        ExteriorAlgebra K ((N × N') ⧸ range (f.prodMap g))) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (fun i ↦ (range (f.prodMap g)).mkQ (y i, 0))
        fun j ↦ (range (f.prodMap g)).mkQ (0, y' j)) := by
  rw [detLineCokerProdMap, LinearEquiv.trans_apply, LinearEquiv.detLineCongr_symm,
    LinearEquiv.coe_detLineCongr, coe_detLineProdEquiv_tmul, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  induction i using Fin.addCases <;> simp [LinearEquiv.symm_apply_eq]

section

variable {P Q P' Q' : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  [AddCommGroup P'] [Module K P'] [AddCommGroup Q'] [Module K Q'] (f' : P →ₗ[K] Q)
  (g' : P' →ₗ[K] Q') [FiniteDimensional K (Q ⧸ range f')] [FiniteDimensional K (Q' ⧸ range g')]

/-- An isomorphism `e` of the cokernels of `f.prodMap g` and `f'.prodMap g'` which, read through
`coker (f.prodMap g) = coker f × coker g` and `coker (f'.prodMap g') = coker f' × coker g'`, is
an isomorphism `ε` of the products acts on `detLineCokerProdMap` as `ε` acts on the determinant
lines of the products. -/
private theorem detLineCongr_detLineCokerProdMap_of_forall
    (e : ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[K] ((Q × Q') ⧸ range (f'.prodMap g')))
    (ε : ((N ⧸ range f) × (N' ⧸ range g)) ≃ₗ[K] ((Q ⧸ range f') × (Q' ⧸ range g')))
    (he : ∀ a b, e ((range (f.prodMap g)).mkQ (a, b)) =
      (cokerProdMapEquiv f' g').symm (ε ((range f).mkQ a, (range g).mkQ b)))
    (t : TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g)) :
    e.detLineCongr (detLineCokerProdMap f g t) =
      detLineCokerProdMap f' g'
        ((detLineProdEquiv K _ _).symm (ε.detLineCongr (detLineProdEquiv K _ _ t))) := by
  -- Unfold both cokernel isomorphisms.
  simp only [detLineCokerProdMap, LinearEquiv.trans_apply, LinearEquiv.detLineCongr_symm,
    LinearEquiv.apply_symm_apply]
  set κ := cokerProdMapEquiv f g
  set κ' := cokerProdMapEquiv f' g'
  have hκ (a : N) (b : N') : κ.symm ((range f).mkQ a, (range g).mkQ b) =
      (range (f.prodMap g)).mkQ (a, b) :=
    cokerProdMapEquiv_symm_mk f g a b
  -- Read through `κ` and `κ'`, the isomorphism `e` is `ε`.
  have hκe : κ.symm.trans e = ε.trans κ'.symm := by
    ext ⟨a, b⟩
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    simp only [LinearEquiv.trans_apply]
    rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, hκ, he]
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans, hκe,
    LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply]

/-- The dual form of `detLineCongr_detLineCokerProdMap_of_forall`: if the inverse of the
isomorphism of cokernel lines induced by `e` reads as `Ψ` on the tensor products of the cokernel
lines of the summands, and `Φ` is the transpose of `Ψ` under `dualDistribEquiv`, then
transporting a functional on the cokernel line along `e` acts on its two dual factors by `Φ`. -/
private theorem dualDistribEquiv_symm_dualMap_detLineCokerProdMap_of_forall
    (e : ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[K] ((Q × Q') ⧸ range (f'.prodMap g')))
    (Ψ : TauCeti.detLine K (Q ⧸ range f') ⊗[K] TauCeti.detLine K (Q' ⧸ range g') →ₗ[K]
      TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g))
    (Φ : Dual K (TauCeti.detLine K (N ⧸ range f)) ⊗[K] Dual K (TauCeti.detLine K (N' ⧸ range g))
      →ₗ[K] Dual K (TauCeti.detLine K (Q ⧸ range f')) ⊗[K]
        Dual K (TauCeti.detLine K (Q' ⧸ range g')))
    (h : ∀ t, e.detLineCongr.symm (detLineCokerProdMap f' g' t) = detLineCokerProdMap f g (Ψ t))
    (hΦ : ∀ ψ t, dualDistribEquiv K _ _ (Φ ψ) t = dualDistribEquiv K _ _ ψ (Ψ t))
    (φ : Dual K (TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g)))) :
    (dualDistribEquiv K _ _).symm
        ((detLineCokerProdMap f' g').dualMap (φ ∘ₗ e.detLineCongr.symm.toLinearMap)) =
      Φ ((dualDistribEquiv K _ _).symm ((detLineCokerProdMap f g).dualMap φ)) := by
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun t ↦ ?_
  rw [hΦ, LinearEquiv.apply_symm_apply]
  simp only [LinearEquiv.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]

end

/-- Exchanging the summands of the cokernel: if
`e : coker (f.prodMap g) ≃ coker (g.prodMap f)` swaps the two components, the cokernel factors
are exchanged with the sign `(-1) ^ (dim coker f * dim coker g)`. -/
private theorem detLineCongr_detLineCokerProdMap
    (e : ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[K] ((N' × N) ⧸ range (g.prodMap f)))
    (he : ∀ x, e ((range (f.prodMap g)).mkQ x) = (range (g.prodMap f)).mkQ x.swap)
    (t : TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g)) :
    e.detLineCongr (detLineCokerProdMap f g t) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (N' ⧸ range g)) •
        detLineCokerProdMap g f (TensorProduct.comm K _ _ t) := by
  rw [detLineCongr_detLineCokerProdMap_of_forall f g g f e (LinearEquiv.prodComm K _ _)
      (fun a b ↦ by rw [he, LinearEquiv.eq_symm_apply]; simp) t,
    detLineCongr_prodComm_detLineProdEquiv, map_smul, LinearEquiv.symm_apply_apply, map_smul]

/-- The dual of `detLineCokerProdMap` under an exchange `e` of the summands of the cokernel. -/
private theorem dualDistribEquiv_symm_dualMap_detLineCokerProdMap
    (e : ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[K] ((N' × N) ⧸ range (g.prodMap f)))
    (he : ∀ x, e ((range (f.prodMap g)).mkQ x) = (range (g.prodMap f)).mkQ x.swap)
    (φ : Dual K (TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g)))) :
    (dualDistribEquiv K _ _).symm
        ((detLineCokerProdMap g f).dualMap (φ ∘ₗ e.detLineCongr.symm.toLinearMap)) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (N' ⧸ range g)) •
        TensorProduct.comm K _ _
          ((dualDistribEquiv K _ _).symm ((detLineCokerProdMap f g).dualMap φ)) := by
  rw [dualDistribEquiv_symm_dualMap_detLineCokerProdMap_of_forall f g g f e
      ((-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (N' ⧸ range g)) •
        (TensorProduct.comm K _ _).toLinearMap)
      ((-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (N' ⧸ range g)) •
        (TensorProduct.comm K _ _).toLinearMap) (fun t ↦ ?_) (fun ψ s ↦ ?_) φ,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
  · have h := detLineCongr_detLineCokerProdMap f g e he ((TensorProduct.comm K _ _).symm t)
    rw [LinearEquiv.apply_symm_apply, TensorProduct.comm_symm] at h
    rw [LinearEquiv.symm_apply_eq, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul,
        map_smul,
      h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  -- `dualDistribEquiv` commutes with exchanging the tensor factors (`dualDistrib_apply_comm`).
  · simp only [LinearMap.smul_apply, map_smul, LinearEquiv.coe_toLinearMap]
    congr 1
    simpa only [← toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap] using
      (TensorProduct.dualDistrib_apply_comm ψ s).symm

variable [FiniteDimensional K (N'' ⧸ range k)]

/-- Reassociating the cokernel of a triple direct sum: if
`e : coker ((f.prodMap g).prodMap k) ≃ coker (f.prodMap (g.prodMap k))` is induced by the
associator, the cokernel isomorphisms are compatible with the associator of the tensor products. -/
private theorem detLineCongr_detLineCokerProdMap_assoc
    (e : (((N × N') × N'') ⧸ range ((f.prodMap g).prodMap k)) ≃ₗ[K]
      ((N × N' × N'') ⧸ range (f.prodMap (g.prodMap k))))
    (he : ∀ x, e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.prodAssoc K N N' N'' x))
    (s : (TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g)) ⊗[K]
      TauCeti.detLine K (N'' ⧸ range k)) :
    e.detLineCongr (detLineCokerProdMap (f.prodMap g) k
        ((detLineCokerProdMap f g).toLinearMap.rTensor _ s)) =
      detLineCokerProdMap f (g.prodMap k)
        ((detLineCokerProdMap g k).toLinearMap.lTensor _ (TensorProduct.assoc K _ _ _ s)) := by
  simp only [detLineCokerProdMap, LinearEquiv.detLineCongr_symm, LinearEquiv.trans_apply]
  refine detLineCongr_detLineProdEquiv_assoc_of_equiv _ _ _ _ e (fun a b c ↦ ?_) s
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  induction c using Submodule.Quotient.induction_on
  simp [he]

/-- The dual cokernel isomorphisms of a triple direct sum are compatible with the associators. -/
private theorem assoc_rTensor_dualDistribEquiv_symm_dualMap_detLineCokerProdMap
    (e : (((N × N') × N'') ⧸ range ((f.prodMap g).prodMap k)) ≃ₗ[K]
      ((N × N' × N'') ⧸ range (f.prodMap (g.prodMap k))))
    (he : ∀ x, e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.prodAssoc K N N' N'' x))
    (φ : Dual K (TauCeti.detLine K (((N × N') × N'') ⧸ range ((f.prodMap g).prodMap k)))) :
    TensorProduct.assoc K _ _ _
        (((detLineCokerProdMap f g).dualMap.trans
            (dualDistribEquiv K _ _).symm).toLinearMap.rTensor _
          ((dualDistribEquiv K _ _).symm ((detLineCokerProdMap (f.prodMap g) k).dualMap φ))) =
      ((detLineCokerProdMap g k).dualMap.trans (dualDistribEquiv K _ _).symm).toLinearMap.lTensor _
        ((dualDistribEquiv K _ _).symm ((detLineCokerProdMap f (g.prodMap k)).dualMap
          (φ ∘ₗ e.detLineCongr.symm.toLinearMap))) := by
  -- Both sides are the values at `φ` of isomorphisms. Compare their inverses on pure tensors
  -- `d₁ ⊗ (d₂ ⊗ d₃)`, evaluated on the images of pure tensors of the three cokernel lines.
  have H : (((detLineCokerProdMap (f.prodMap g) k).dualMap.trans
        (dualDistribEquiv K _ _).symm).trans
        (((detLineCokerProdMap f g).dualMap.trans (dualDistribEquiv K _ _).symm).rTensor _)).trans
        (TensorProduct.assoc K _ _ _) =
      (e.detLineCongr.symm.dualMap.trans
        ((detLineCokerProdMap f (g.prodMap k)).dualMap.trans (dualDistribEquiv K _ _).symm)).trans
        (((detLineCokerProdMap g k).dualMap.trans (dualDistribEquiv K _ _).symm).lTensor _) := by
    refine LinearEquiv.symm_bijective.injective (LinearEquiv.toLinearMap_injective
      (TensorProduct.ext_threefold' fun d₁ d₂ d₃ ↦ LinearMap.ext fun x ↦ ?_))
    obtain ⟨s, rfl⟩ := (((detLineCokerProdMap f g).rTensor _).trans
      (detLineCokerProdMap (f.prodMap g) k)).surjective x
    induction s using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul ab c =>
      induction ab using TensorProduct.inductionOn with
      | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
      | tmul a b =>
        have hx := detLineCongr_detLineCokerProdMap_assoc f g k e he ((a ⊗ₜ b) ⊗ₜ c)
        simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, assoc_tmul,
          LinearEquiv.coe_toLinearMap] at hx
        -- Both sides evaluate to the product of `d₁ a`, `d₂ b` and `d₃ c`, in different orders.
        simp only [LinearEquiv.trans_symm, LinearEquiv.symm_rTensor, LinearEquiv.symm_symm,
          LinearEquiv.dualMap_symm, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
              assoc_symm_tmul,
          LinearEquiv.rTensor_tmul, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
          dualDistribEquiv_tmul_tmul, LinearEquiv.detLineCongr_symm, LinearEquiv.symm_lTensor,
          LinearEquiv.lTensor_tmul, hx]
        ring
  have hφ : e.detLineCongr.symm.dualMap φ = φ ∘ₗ e.detLineCongr.symm.toLinearMap :=
    LinearMap.ext fun _ ↦ LinearEquiv.dualMap_apply _ _ _
  have := congr($H φ)
  simp only [LinearEquiv.trans_apply, hφ] at this
  exact this

end Cokernel

variable [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)]

/-- **The determinant line of a direct sum.** For linear maps `f : M → N` and `g : M' → N'`
with finite-dimensional kernels and cokernels, the isomorphism
`det (f.prodMap g) ≃ det f ⊗ det g` of determinant lines
`det f = det (ker f) ⊗ (det (coker f))^*`. It is assembled from
`ker (f.prodMap g) = ker f × ker g`, `coker (f.prodMap g) = coker f × coker g` and
`TauCeti.detLineProdEquiv`, and carries the Koszul sign `(-1) ^ (dim (coker f) * dim (ker g))` of
moving `(det (coker f))^*` past `det (ker g)`. Its value is `LinearMap.detLineProdMapEquiv_tmul`,
and exchanging `f` and `g` costs `(-1) ^ (ind f * ind g)`
(`LinearMap.detLineProdMapEquiv_detLineCongr_prodComm`). -/
def detLineProdMapEquiv : (f.prodMap g).detLine ≃ₗ[K] f.detLine ⊗[K] g.detLine :=
  TensorProduct.congr
      ((LinearEquiv.smulOfNeZero K _ ((-1) ^ (finrank K (N ⧸ range f) * finrank K (ker g)))
          (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))).trans (detLineKerProdMap f g))
      ((detLineCokerProdMap f g).dualMap.trans (dualDistribEquiv K _ _).symm) ≪≫ₗ
    TensorProduct.tensorTensorTensorComm K _ _ _ _

/-- **The value of `LinearMap.detLineProdMapEquiv` on exterior products.** Let `u` and `w` be
families of `dim (ker f)` and `dim (ker g)` kernel vectors, and `y`, `y'` families of
`dim (coker f)` and `dim (coker g)` vectors of `N` and `N'`. Let `β` be the exterior product of the
kernel vectors `(uᵢ, 0)` followed by `(0, wⱼ)` of `f.prodMap g`, and `γ` the exterior product of
the classes of `(yᵢ, 0)` followed by `(0, y'ⱼ)` in its cokernel. Pairing the dual factors of the
image of `β ⊗ φ` with the exterior products of the classes of `y` and of `y'` gives
`(-1) ^ (dim (coker f) * dim (ker g)) * φ γ` times `(u₁ ∧ ⋯) ⊗ (w₁ ∧ ⋯)`. When the classes of `y`
and `y'` are bases of the cokernels their exterior products span the cokernel lines, so this
determines the image. -/
theorem detLineProdMapEquiv_tmul (u : Fin (finrank K (ker f)) → ker f)
    (w : Fin (finrank K (ker g)) → ker g) (y : Fin (finrank K (N ⧸ range f)) → N)
    (y' : Fin (finrank K (N' ⧸ range g)) → N') {β : TauCeti.detLine K (ker (f.prodMap g))}
    (hβ : (β : ExteriorAlgebra K (ker (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
      (Fin.append (fun i ↦ ⟨(u i, 0), by simp⟩) fun j ↦ ⟨(0, w j), by simp⟩))
    {γ : TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g))}
    (hγ : (γ : ExteriorAlgebra K ((N × N') ⧸ range (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
      (Fin.append (fun i ↦ (range (f.prodMap g)).mkQ (y i, 0))
        fun j ↦ (range (f.prodMap g)).mkQ (0, y' j)))
    (φ : Dual K (TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g)))) :
    TensorProduct.map
        ((TensorProduct.rid K (TauCeti.detLine K (ker f))).toLinearMap ∘ₗ
          (Dual.eval K _ (exteriorPower.ιMulti K _ ((range f).mkQ ∘ y))).lTensor _)
        ((TensorProduct.rid K (TauCeti.detLine K (ker g))).toLinearMap ∘ₗ
          (Dual.eval K _ (exteriorPower.ιMulti K _ ((range g).mkQ ∘ y'))).lTensor _)
        (detLineProdMapEquiv f g (β ⊗ₜ φ)) =
      ((-1) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) * φ γ) •
        (exteriorPower.ιMulti K _ u ⊗ₜ exteriorPower.ιMulti K _ w) := by
  have hγ' : detLineCokerProdMap f g (exteriorPower.ιMulti K _ ((range f).mkQ ∘ y) ⊗ₜ
      exteriorPower.ιMulti K _ ((range g).mkQ ∘ y')) = γ :=
    Subtype.ext (by rw [coe_detLineCokerProdMap_tmul, hγ])
  simp only [detLineProdMapEquiv, LinearEquiv.trans_apply, congr_tmul,
    LinearEquiv.smulOfNeZero_apply, map_smul, detLineKerProdMap_apply f g u w hβ, smul_tmul',
    map_lTensor_eval_tensorTensorTensorComm_tmul, ← toLinearMap_dualDistribEquiv,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, hγ',
        smul_smul]
  rw [mul_comm]

/-- **Exchanging the summands of a direct sum** multiplies `LinearMap.detLineProdMapEquiv` by
`(-1) ^ (ind f * ind g)`. The swaps `M × M' ≃ M' × M` and `N × N' ≃ N' × N` carry `f.prodMap g`
to `g.prodMap f`, and so induce `det (f.prodMap g) ≃ det (g.prodMap f)`
(`LinearMap.detLineCongr`); followed by `detLineProdMapEquiv g f`, this is
`detLineProdMapEquiv f g` followed by the exchange of the tensor factors, up to the sign
`(-1) ^ ((dim ker f + dim coker f) * (dim ker g + dim coker g))`, whose parity is that of
`ind f * ind g`. -/
theorem detLineProdMapEquiv_detLineCongr_prodComm (x : (f.prodMap g).detLine) :
    detLineProdMapEquiv g f ((f.prodMap g).detLineCongr (LinearEquiv.prodComm K M M')
        (LinearEquiv.prodComm K N N') (by ext <;> simp) x) =
      (-1 : K) ^ ((finrank K (ker f) + finrank K (N ⧸ range f)) *
          (finrank K (ker g) + finrank K (N' ⧸ range g))) •
        TensorProduct.comm K _ _ (detLineProdMapEquiv f g x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [map_add, h, h', smul_add]
  | tmul β φ =>
    rw [detLineCongr_tmul]
    simp only [detLineProdMapEquiv, LinearEquiv.trans_apply, congr_tmul,
      LinearEquiv.smulOfNeZero_apply, map_smul]
    have hsq : (g.prodMap f) ∘ₗ (LinearEquiv.prodComm K M M').toLinearMap =
        (LinearEquiv.prodComm K N N').toLinearMap ∘ₗ f.prodMap g := by
      ext <;> simp
    have hK := detLineKerProdMap_detLineCongr f g ((LinearEquiv.prodComm K M M').ofSubmodules _ _
      ((f.prodMap g).map_ker_eq_ker_of_comp_eq (LinearEquiv.prodComm K M M').surjective
        (LinearEquiv.prodComm K N N').injective hsq)) (fun x ↦ by simp) β
    have hC := dualDistribEquiv_symm_dualMap_detLineCokerProdMap f g
      (Submodule.Quotient.equiv _ _ (LinearEquiv.prodComm K N N')
        ((f.prodMap g).map_range_eq_range_of_comp_eq (LinearEquiv.prodComm K M M').surjective hsq))
      (fun x ↦ by simp) φ
    simp only [hK, hC, ← smul_tmul', tmul_smul, map_smul,
      tensorTensorTensorComm_comm_tmul_comm, smul_smul]
    congr 1
    -- The two signs differ by `(-1) ^ (2 * (dim coker f * dim ker g))`.
    rw [← pow_add, ← pow_add, ← pow_add, show ∀ a b c d : ℕ,
        (a + b) * (c + d) + b * c = b * d + (d * a + a * c) + 2 * (b * c) by intros; ring,
      pow_add (-1 : K) _ (2 * _), pow_mul (-1 : K) 2, neg_one_sq, one_pow, mul_one]

/-- **The direct sum isomorphism through the splittings of kernel and cokernel.** Let `eA`
identify `ker f × ker g` with the kernel of `f.prodMap g` and `eD` identify
`coker f × coker g` with its cokernel, both componentwise. Gathering
`(det (ker f) ⊗ (det (coker f))^*) ⊗ (det (ker g) ⊗ (det (coker g))^*)` into
`det (ker f × ker g) ⊗ (det (coker f × coker g))^*` by `TauCeti.detLineTensorDualProdEquiv`,
which carries no sign, and transporting along `eA` and `eD` gives an element of the determinant
line of `f.prodMap g`; `LinearMap.detLineProdMapEquiv` sends it back to the original tensor times
the Koszul sign `(-1) ^ (dim (coker f) * dim (ker g))` of moving `(det (coker f))^*` past
`det (ker g)`. -/
theorem detLineProdMapEquiv_congr_detLineTensorDualProdEquiv
    (eA : (ker f × ker g) ≃ₗ[K] ker (f.prodMap g))
    (heA : ∀ x, (eA x : M × M') = ((x.1 : M), (x.2 : M')))
    (eD : ((N ⧸ range f) × (N' ⧸ range g)) ≃ₗ[K] (N × N') ⧸ range (f.prodMap g))
    (heD : ∀ y y', eD ((range f).mkQ y, (range g).mkQ y') = (range (f.prodMap g)).mkQ (y, y'))
    (y₁ : f.detLine) (y₂ : g.detLine) :
    detLineProdMapEquiv f g (TensorProduct.congr eA.detLineCongr eD.detLineCongr.symm.dualMap
        (detLineTensorDualProdEquiv K _ _ _ _ (y₁ ⊗ₜ y₂))) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) • (y₁ ⊗ₜ y₂) := by
  -- Read through the splittings used by `detLineProdMapEquiv`, `eA` and `eD` are identities.
  have hA : eA.trans (kerProdMapEquiv f g) = LinearEquiv.refl K _ := by
    ext x <;> simp [heA]
  have hD : (cokerProdMapEquiv f g).symm.trans eD.symm = LinearEquiv.refl K _ := by
    simp only [Submodule.mkQ_apply] at heD
    refine LinearEquiv.ext fun ⟨a, b⟩ ↦ ?_
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    simp [LinearEquiv.symm_apply_eq, heD]
  induction y₁ using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', smul_add]
  | tmul a₁ φ₁ =>
    induction y₂ using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, hx, hx', smul_add]
    | tmul a₂ φ₂ =>
      simp only [detLineTensorDualProdEquiv_tmul, TensorProduct.congr_tmul, detLineProdMapEquiv,
        LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul, detLineKerProdMap,
        detLineCokerProdMap]
      have hA' := LinearEquiv.congr_fun (congrArg LinearEquiv.detLineCongr hA)
        (detLineProdEquiv K _ _ (a₁ ⊗ₜ a₂))
      have hD' (t : TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g)) :=
        LinearEquiv.congr_fun (congrArg LinearEquiv.detLineCongr hD) (detLineProdEquiv K _ _ t)
      simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.detLineCongr_refl,
        LinearEquiv.trans_apply, LinearEquiv.refl_apply] at hA' hD'
      have hφ : ((detLineProdEquiv K (N ⧸ range f) (N' ⧸ range g)).trans
            (cokerProdMapEquiv f g).detLineCongr.symm).dualMap
          (eD.detLineCongr.symm.dualMap (detLineDualProdEquiv K _ _ (φ₁ ⊗ₜ φ₂))) =
          dualDistribEquiv K _ _ (φ₁ ⊗ₜ φ₂) := by
        refine LinearMap.ext fun t ↦ ?_
        simp only [LinearEquiv.dualMap_apply, LinearEquiv.trans_apply,
          LinearEquiv.detLineCongr_symm, hD']
        induction t using TensorProduct.inductionOn with
        | add s t hs ht => simp only [map_add, hs, ht]
        | tmul c₁ c₂ => rw [detLineDualProdEquiv_tmul_apply, dualDistribEquiv_tmul_tmul, mul_comm]
      rw [hφ, LinearEquiv.symm_apply_apply]
      simp only [hA', LinearEquiv.symm_apply_apply, ← smul_tmul', map_smul,
        tensorTensorTensorComm_tmul]

/-- The inverse form of `LinearMap.detLineProdMapEquiv_congr_detLineTensorDualProdEquiv`: the
inverse of the direct sum isomorphism is `TauCeti.detLineTensorDualProdEquiv` read through
componentwise splittings `eA` and `eD` of the kernel and cokernel of `f.prodMap g`, up to the sign
`(-1) ^ (dim (coker f) * dim (ker g))`. -/
theorem detLineProdMapEquiv_symm_tmul
    (eA : (ker f × ker g) ≃ₗ[K] ker (f.prodMap g))
    (heA : ∀ x, (eA x : M × M') = ((x.1 : M), (x.2 : M')))
    (eD : ((N ⧸ range f) × (N' ⧸ range g)) ≃ₗ[K] (N × N') ⧸ range (f.prodMap g))
    (heD : ∀ y y', eD ((range f).mkQ y, (range g).mkQ y') = (range (f.prodMap g)).mkQ (y, y'))
    (y₁ : f.detLine) (y₂ : g.detLine) :
    (detLineProdMapEquiv f g).symm (y₁ ⊗ₜ y₂) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) •
        TensorProduct.congr eA.detLineCongr eD.detLineCongr.symm.dualMap
          (detLineTensorDualProdEquiv K _ _ _ _ (y₁ ⊗ₜ y₂)) := by
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.map_smul,
    detLineProdMapEquiv_congr_detLineTensorDualProdEquiv f g eA heA eD heD, smul_smul,
    ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow, one_smul]

/-- The direct sum of nonzero elements of determinant lines is nonzero. -/
theorem detLineProdMapEquiv_symm_tmul_ne_zero {y₁ : f.detLine} {y₂ : g.detLine} (hy₁ : y₁ ≠ 0)
    (hy₂ : y₂ ≠ 0) : (detLineProdMapEquiv f g).symm (y₁ ⊗ₜ y₂) ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff _).2 (TauCeti.tmul_ne_zero hy₁ hy₂)

/-- The direct sum of nonzero elements of determinant lines, multiplied by a sign `(-1) ^ n`, is
nonzero. -/
theorem neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero (n : ℕ) {y₁ : f.detLine}
    {y₂ : g.detLine} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    (-1 : K) ^ n • (detLineProdMapEquiv f g).symm (y₁ ⊗ₜ y₂) ≠ 0 :=
  smul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (detLineProdMapEquiv_symm_tmul_ne_zero f g hy₁ hy₂)

/-- **The direct sum of the generators of bijective maps.** For bijective maps `f` and `g`, the
direct sum isomorphism sends the generator of `det (f.prodMap g)` given by bijectivity
(`LinearMap.detLineEquivOfBijective`) to the tensor product of the generators of `det f` and
`det g`. All kernels and cokernels vanish, so the Koszul sign is `1`. -/
theorem detLineProdMapEquiv_detLineEquivOfBijective_symm_one (hf : Function.Bijective f)
    (hg : Function.Bijective g) :
    detLineProdMapEquiv f g ((detLineEquivOfBijective (hf.prodMap hg)).symm 1) =
      (detLineEquivOfBijective hf).symm 1 ⊗ₜ (detLineEquivOfBijective hg).symm 1 := by
  have hkf := finrank_ker_eq_zero_of_injective hf.1
  have hkg := finrank_ker_eq_zero_of_injective hg.1
  have hcf := finrank_quotient_range_eq_zero_of_surjective hf.2
  have hcg := finrank_quotient_range_eq_zero_of_surjective hg.2
  have hfg : Function.Bijective (f.prodMap g) := hf.prodMap hg
  have hk := finrank_ker_eq_zero_of_injective hfg.1
  have hc := finrank_quotient_range_eq_zero_of_surjective hfg.2
  rw [← LinearEquiv.eq_symm_apply, LinearEquiv.symm_apply_eq,
    detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hf,
    detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hg,
    detLineProdMapEquiv_symm_tmul f g (kerProdMapEquiv f g).symm
      (coe_kerProdMapEquiv_symm_apply f g) (cokerProdMapEquiv f g).symm
      (cokerProdMapEquiv_symm_mk f g),
    show (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) = 1 by simp [hcf],
    one_smul, TauCeti.detLineTensorDualProdEquiv_tmul, congr_tmul]
  -- The kernel factor is the empty exterior product of the zero kernel of `f.prodMap g`.
  have hA : (kerProdMapEquiv f g).symm.detLineCongr (TauCeti.detLineProdEquiv K _ _
      (exteriorPower.ιMulti K _ 0 ⊗ₜ exteriorPower.ιMulti K _ 0)) =
        exteriorPower.ιMulti K _ (Fin.elim0 ∘ Fin.cast hk) := by
    refine Subtype.ext ?_
    rw [LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (TauCeti.coe_detLineProdEquiv_tmul _ _),
      exteriorPower.ιMulti_apply_coe,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast
        (show 0 = finrank K (ker f) + finrank K (ker g) by omega),
      ExteriorAlgebra.ιMulti_zero_apply, ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hk.symm,
      ExteriorAlgebra.ιMulti_zero_apply]
  -- The cokernel factor is evaluated at the empty exterior product of the zero cokernel.
  have hγ : (cokerProdMapEquiv f g).symm.detLineCongr.symm
      (exteriorPower.ιMulti K _ (Fin.elim0 ∘ Fin.cast hc)) =
        TauCeti.detLineProdEquiv K _ _ ((TauCeti.detLineEquivOfFinrankEqZero hcf).symm 1 ⊗ₜ
          (TauCeti.detLineEquivOfFinrankEqZero hcg).symm 1) := by
    refine Subtype.ext ?_
    rw [LinearEquiv.detLineCongr_symm, LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _
        (exteriorPower.ιMulti_apply_coe _ _ _), TauCeti.detLineEquivOfFinrankEqZero_symm_one,
      TauCeti.detLineEquivOfFinrankEqZero_symm_one, TauCeti.coe_detLineProdEquiv_tmul,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hc.symm, ExteriorAlgebra.ιMulti_zero_apply,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast
        (show 0 = finrank K (N ⧸ range f) + finrank K (N' ⧸ range g) by omega),
      ExteriorAlgebra.ιMulti_zero_apply]
  rw [hA, detLineEquivOfBijective_tmul_ιMulti hfg _ _ (Fin.elim0 ∘ Fin.cast hc),
    LinearEquiv.dualMap_apply, hγ, TauCeti.detLineDualProdEquiv_tmul_apply]
  simp

/-- **Bijective trivializations multiply.** For bijective maps `f` and `g`, reading the direct sum
of `x ∈ det f` and `y ∈ det g` in the trivialization of `det (f.prodMap g)` given by bijectivity
gives the product of the readings of `x` and `y` (`LinearMap.detLineEquivOfBijective`). So the
direct sum isomorphism carries the orientations given by bijectivity to the orientation given by
bijectivity. -/
theorem detLineEquivOfBijective_detLineProdMapEquiv_symm_tmul (hf : Function.Bijective f)
    (hg : Function.Bijective g) (x : f.detLine) (y : g.detLine) :
    detLineEquivOfBijective (hf.prodMap hg) ((detLineProdMapEquiv f g).symm (x ⊗ₜ y)) =
      detLineEquivOfBijective hf x * detLineEquivOfBijective hg y := by
  -- Every element of the determinant line of a bijective map is a multiple of its generator.
  have hx : x = detLineEquivOfBijective hf x • (detLineEquivOfBijective hf).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have hy : y = detLineEquivOfBijective hg y • (detLineEquivOfBijective hg).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [hx, hy, smul_tmul_smul, map_smul,
    ← detLineProdMapEquiv_detLineEquivOfBijective_symm_one f g hf hg]
  simp

/-! ### Naturality of the direct sum isomorphism -/

section Naturality

variable {P Q P' Q' : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  [AddCommGroup P'] [Module K P'] [AddCommGroup Q'] [Module K Q'] {f' : P →ₗ[K] Q}
  {g' : P' →ₗ[K] Q'} [FiniteDimensional K (ker f')] [FiniteDimensional K (ker g')]
  [FiniteDimensional K (Q ⧸ range f')] [FiniteDimensional K (Q' ⧸ range g')]
  (e₁ : M ≃ₗ[K] P) (e₂ : N ≃ₗ[K] Q) (e₁' : M' ≃ₗ[K] P') (e₂' : N' ≃ₗ[K] Q')
  (hf : f' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
  (hg : g' ∘ₗ e₁'.toLinearMap = e₂'.toLinearMap ∘ₗ g)

omit [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)]
  [FiniteDimensional K (Q ⧸ range f')] [FiniteDimensional K (Q' ⧸ range g')] in
/-- Naturality of `detLineKerProdMap`: an isomorphism of kernels of the direct sums acting as
`e₁ × e₁'` corresponds to the isomorphisms of the kernels of the summands. -/
private theorem detLineKerProdMap_detLineCongr_prodCongr
    (e : ker (f.prodMap g) ≃ₗ[K] ker (f'.prodMap g'))
    (he : ∀ x, (e x : P × P') = e₁.prodCongr e₁' x) (β : TauCeti.detLine K (ker (f.prodMap g))) :
    detLineKerProdMap f' g' (e.detLineCongr β) =
      TensorProduct.map
        (e₁.ofSubmodules _ _
          (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective hf)).detLineCongr.toLinearMap
        (e₁'.ofSubmodules _ _
          (g.map_ker_eq_ker_of_comp_eq e₁'.surjective e₂'.injective hg)).detLineCongr.toLinearMap
        (detLineKerProdMap f g β) := by
  obtain ⟨t, rfl⟩ := (detLineKerProdMap f g).symm.surjective β
  rw [LinearEquiv.apply_symm_apply]
  simp only [detLineKerProdMap, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.detLineCongr_symm, LinearEquiv.symm_apply_eq]
  -- Read through the kernel splittings, the isomorphism `e` is the product of the kernel
  -- isomorphisms.
  have hκ : (kerProdMapEquiv f g).symm.trans (e.trans (kerProdMapEquiv f' g')) =
      (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective hf)).prodCongr
        (e₁'.ofSubmodules _ _ (g.map_ker_eq_ker_of_comp_eq e₁'.surjective e₂'.injective hg)) := by
    ext x <;> simp [he]
  rw [← TensorProduct.toLinearMap_congr, LinearEquiv.coe_toLinearMap,
    ← detLineCongr_prodCongr_detLineProdEquiv, ← hκ]
  simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply]

omit [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)] [FiniteDimensional K (ker f')]
  [FiniteDimensional K (ker g')] in
/-- Naturality of `detLineCokerProdMap`: an isomorphism of cokernels of the direct sums induced by
`e₂ × e₂'` corresponds to the isomorphisms of the cokernels of the summands. -/
private theorem detLineCongr_detLineCokerProdMap_prodCongr
    (e : ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[K] ((Q × Q') ⧸ range (f'.prodMap g')))
    (he : ∀ x, e ((range (f.prodMap g)).mkQ x) = (range (f'.prodMap g')).mkQ (e₂.prodCongr e₂' x))
    (t : TauCeti.detLine K (N ⧸ range f) ⊗[K] TauCeti.detLine K (N' ⧸ range g)) :
    e.detLineCongr (detLineCokerProdMap f g t) =
      detLineCokerProdMap f' g' (TensorProduct.congr
        (Submodule.Quotient.equiv _ _ e₂
          (f.map_range_eq_range_of_comp_eq e₁.surjective hf)).detLineCongr
        (Submodule.Quotient.equiv _ _ e₂'
          (g.map_range_eq_range_of_comp_eq e₁'.surjective hg)).detLineCongr t) := by
  rw [detLineCongr_detLineCokerProdMap_of_forall f g f' g' e
      ((Submodule.Quotient.equiv _ _ e₂
          (f.map_range_eq_range_of_comp_eq e₁.surjective hf)).prodCongr
        (Submodule.Quotient.equiv _ _ e₂'
          (g.map_range_eq_range_of_comp_eq e₁'.surjective hg)))
      (fun a b ↦ by rw [he, LinearEquiv.eq_symm_apply]; simp) t,
    detLineCongr_prodCongr_detLineProdEquiv, LinearEquiv.symm_apply_apply]

/-- `tensorTensorTensorComm` intertwines a scalar multiple of `map α β a ⊗ map γ δ d` with the
corresponding image of `(r • a) ⊗ d`. -/
private theorem tensorTensorTensorComm_smul_map_tmul_map {A B C D A' B' C' D' : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup D] [Module K D] [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    [AddCommGroup C'] [Module K C'] [AddCommGroup D'] [Module K D'] (r : K) (a : A ⊗[K] B)
    (d : C ⊗[K] D) (α : A →ₗ[K] A') (β : B →ₗ[K] B') (γ : C →ₗ[K] C') (δ : D →ₗ[K] D') :
    tensorTensorTensorComm K A' B' C' D'
        ((r • TensorProduct.map α β a) ⊗ₜ TensorProduct.map γ δ d) =
      TensorProduct.map (TensorProduct.map α γ) (TensorProduct.map β δ)
        (tensorTensorTensorComm K A B C D ((r • a) ⊗ₜ d)) := by
  rw [← map_smul, ← TensorProduct.map_tmul, ← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply,
    TensorProduct.tensorTensorTensorComm_comp_map, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- Naturality of `LinearMap.detLineProdMapEquiv` for isomorphisms `k` of the kernels and `c` of the
cokernels of the direct sums induced by `e₁ × e₁'` and `e₂ × e₂'`. -/
private theorem detLineProdMapEquiv_detLineCongrKerCoker
    (k : ker (f.prodMap g) ≃ₗ[K] ker (f'.prodMap g'))
    (hk : ∀ x, (k x : P × P') = e₁.prodCongr e₁' x)
    (c : ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[K] ((Q × Q') ⧸ range (f'.prodMap g')))
    (hc : ∀ x, c ((range (f.prodMap g)).mkQ x) = (range (f'.prodMap g')).mkQ (e₂.prodCongr e₂' x))
    (x : (f.prodMap g).detLine) :
    detLineProdMapEquiv f' g' (detLineCongrKerCoker k c x) =
      TensorProduct.map (f.detLineCongr e₁ e₂ hf).toLinearMap
        (g.detLineCongr e₁' e₂' hg).toLinearMap
        (detLineProdMapEquiv f g x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [map_add, h, h']
  | tmul β φ =>
    have hC := detLineCongr_detLineCokerProdMap_prodCongr f g e₁ e₂ e₁' e₂' hf hg c hc
    have hD := dualDistribEquiv_symm_dualMap_detLineCokerProdMap_of_forall f g f' g' c _ _
      (fun t ↦ by rw [LinearEquiv.symm_apply_eq, hC, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply])
      (dualDistribEquiv_map_symm_dualMap_apply
        (Submodule.Quotient.equiv _ _ e₂
          (f.map_range_eq_range_of_comp_eq e₁.surjective hf)).detLineCongr
        (Submodule.Quotient.equiv _ _ e₂'
          (g.map_range_eq_range_of_comp_eq e₁'.surjective hg)).detLineCongr) φ
    rw [detLineCongrKerCoker_tmul]
    simp only [detLineProdMapEquiv, LinearEquiv.trans_apply, congr_tmul,
      LinearEquiv.smulOfNeZero_apply, map_smul]
    -- The Koszul signs agree, the dimensions being preserved by the isomorphisms.
    have hs : (-1 : K) ^ (finrank K (Q ⧸ range f') * finrank K (ker g')) =
        (-1) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) := by
      rw [(e₁'.ofSubmodules _ _
          (g.map_ker_eq_ker_of_comp_eq e₁'.surjective e₂'.injective hg)).finrank_eq,
        (Submodule.Quotient.equiv _ _ e₂
          (f.map_range_eq_range_of_comp_eq e₁.surjective hf)).finrank_eq]
    -- Compare the kernel factors, the signs and the dual cokernel factors, then regroup.
    exact (congrArg (tensorTensorTensorComm K _ _ _ _) (congrArg₂ (· ⊗ₜ ·) (congrArg₂ (· • ·) hs
      (detLineKerProdMap_detLineCongr_prodCongr f g e₁ e₂ e₁' e₂' hf hg k hk β)) hD)).trans
      ((tensorTensorTensorComm_smul_map_tmul_map _ _ _ _ _ _ _).trans
        (congrArg₂ (fun F G ↦ TensorProduct.map F G _) (toLinearMap_detLineCongr f e₁ e₂ hf)
          (toLinearMap_detLineCongr g e₁' e₂' hg)).symm)

/-- **Naturality of the direct sum isomorphism of determinant lines.** Commuting squares
`(e₁, e₂)` from `f` to `f'` and `(e₁', e₂')` from `g` to `g'` give a commuting square
`(e₁ × e₁', e₂ × e₂')` from `f.prodMap g` to `f'.prodMap g'`. Under
`LinearMap.detLineProdMapEquiv`, the transport of `det (f.prodMap g)` along it is the tensor
product of the transports of `det f` and `det g`, with no sign. -/
theorem detLineProdMapEquiv_detLineCongr_prodCongr (x : (f.prodMap g).detLine) :
    detLineProdMapEquiv f' g' ((f.prodMap g).detLineCongr (e₁.prodCongr e₁') (e₂.prodCongr e₂')
        (prodMap_comp_prodCongr_eq_of_comp_eq hf hg) x) =
      TensorProduct.map (f.detLineCongr e₁ e₂ hf).toLinearMap
        (g.detLineCongr e₁' e₂' hg).toLinearMap
        (detLineProdMapEquiv f g x) := by
  rw [detLineCongr_eq_detLineCongrKerCoker]
  exact detLineProdMapEquiv_detLineCongrKerCoker f g e₁ e₂ e₁' e₂' hf hg _
    (fun _ ↦ by simp) _ (fun _ ↦ by simp) x

end Naturality

section OfEq

variable {f₁ : M →ₗ[K] N} {g₁ : M' →ₗ[K] N'} [FiniteDimensional K (ker f₁)]
  [FiniteDimensional K (ker g₁)] [FiniteDimensional K (N ⧸ range f₁)]
  [FiniteDimensional K (N' ⧸ range g₁)]

/-- **The direct sum isomorphism of equal maps.** For `f = f₁` and `g = g₁`, the identification of
the determinant lines of the equal direct sums (`LinearMap.detLineCongrOfEq`) corresponds under
`LinearMap.detLineProdMapEquiv` to the identifications of the determinant lines of the
summands. -/
theorem detLineProdMapEquiv_detLineCongrOfEq (hf : f = f₁) (hg : g = g₁)
    (x : (f.prodMap g).detLine) :
    detLineProdMapEquiv f₁ g₁ (detLineCongrOfEq (congrArg₂ prodMap hf hg) x) =
      TensorProduct.congr (detLineCongrOfEq hf) (detLineCongrOfEq hg)
        (detLineProdMapEquiv f g x) := by
  subst hf hg
  simp

variable {f g} in
/-- **The normalized direct sum of equal maps.** For `f = f₁` and `g = g₁`, the identification of
the determinant lines of the equal direct sums carries the direct sum of `x` and `y`, normalized by
the sign `(-1) ^ (dim (coker f) * dim (coker g))`, to the normalized direct sum of the
identifications of `x` and `y`. Families of direct sums of Fredholm operators are oriented through
this normalization, which absorbs the jumps of the cokernel dimensions. -/
theorem detLineCongrOfEq_neg_one_pow_smul_detLineProdMapEquiv_symm_tmul (hf : f = f₁)
    (hg : g = g₁) (x : f.detLine) (y : g.detLine) :
    detLineCongrOfEq (congrArg₂ prodMap hf hg)
        ((-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (N' ⧸ range g)) •
          (detLineProdMapEquiv f g).symm (x ⊗ₜ y)) =
      (-1 : K) ^ (finrank K (N ⧸ range f₁) * finrank K (N' ⧸ range g₁)) •
        (detLineProdMapEquiv f₁ g₁).symm (detLineCongrOfEq hf x ⊗ₜ detLineCongrOfEq hg y) := by
  subst hf hg
  simp

end OfEq

section Assoc

variable [FiniteDimensional K (ker k)] [FiniteDimensional K (N'' ⧸ range k)]

/-- **Associativity of the direct sum isomorphism of determinant lines.** For linear maps `f`, `g`
and `k` with finite-dimensional kernels and cokernels, the two ways of splitting the determinant
line of a triple direct sum into `det f ⊗ det g ⊗ det k` agree: the associators
`(M × M') × M'' ≃ M × (M' × M'')` and `(N × N') × N'' ≃ N × (N' × N'')` carry
`(f.prodMap g).prodMap k` to `f.prodMap (g.prodMap k)` and so induce
`det ((f.prodMap g).prodMap k) ≃ det (f.prodMap (g.prodMap k))` (`LinearMap.detLineCongr`);
followed by `LinearMap.detLineProdMapEquiv` twice, this is `LinearMap.detLineProdMapEquiv` applied
twice the other way round, followed by the associator of the tensor products. There is no sign:
both sides carry the Koszul sign
`(-1) ^ (dim coker f * dim ker g + dim coker f * dim ker k + dim coker g * dim ker k)` of moving
each cokernel factor past the kernel factors to its right. -/
theorem detLineProdMapEquiv_detLineCongr_prodAssoc (x : ((f.prodMap g).prodMap k).detLine) :
    (detLineProdMapEquiv g k).toLinearMap.lTensor _ (detLineProdMapEquiv f (g.prodMap k)
        (((f.prodMap g).prodMap k).detLineCongr (g := f.prodMap (g.prodMap k))
          (LinearEquiv.prodAssoc K M M' M'') (LinearEquiv.prodAssoc K N N' N'') (by ext <;> simp)
          x)) =
      TensorProduct.assoc K _ _ _ ((detLineProdMapEquiv f g).toLinearMap.rTensor _
        (detLineProdMapEquiv (f.prodMap g) k x)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [LinearEquiv.map_add, LinearMap.map_add, h, h']
  | tmul β φ =>
    have hsq : (f.prodMap (g.prodMap k)) ∘ₗ (LinearEquiv.prodAssoc K M M' M'').toLinearMap =
        (LinearEquiv.prodAssoc K N N' N'').toLinearMap ∘ₗ (f.prodMap g).prodMap k := by
      ext <;> simp
    have hK := assoc_rTensor_detLineKerProdMap f g k
      ((LinearEquiv.prodAssoc K M M' M'').ofSubmodules _ _
        (((f.prodMap g).prodMap k).map_ker_eq_ker_of_comp_eq
          (LinearEquiv.prodAssoc K M M' M'').surjective
          (LinearEquiv.prodAssoc K N N' N'').injective hsq)) (fun x ↦ by simp) β
    have hC := assoc_rTensor_dualDistribEquiv_symm_dualMap_detLineCokerProdMap f g k
      (Submodule.Quotient.equiv _ _ (LinearEquiv.prodAssoc K N N' N'')
        (((f.prodMap g).prodMap k).map_range_eq_range_of_comp_eq
          (LinearEquiv.prodAssoc K M M' M'').surjective hsq)) (fun x ↦ by simp) φ
    simp only [detLineCongr_tmul, detLineProdMapEquiv, LinearEquiv.coe_trans,
      TensorProduct.toLinearMap_congr, LinearEquiv.trans_apply, congr_tmul]
    refine (TensorProduct.assoc_rTensor_comp_map_tensorTensorTensorComm_tmul ?_ hC).symm
    -- The kernel factors: `hK` up to the Koszul signs, which agree on both sides.
    simp only [LinearEquiv.toLinearMap_smulOfNeZero, LinearMap.comp_smul, LinearMap.comp_id,
      LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
      LinearEquiv.smulOfNeZero_apply, map_smul, hK, smul_smul]
    rw [← pow_add, ← pow_add]
    congr 2
    rw [finrank_quotient_range_prodMap, finrank_ker_prodMap]
    ring

end Assoc

end LinearMap
