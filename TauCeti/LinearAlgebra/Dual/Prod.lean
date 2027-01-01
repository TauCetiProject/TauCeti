/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Dual maps of direct sums

The dual map of a direct sum `f ⊕ g : M × M' → N × N'` is the direct sum `f^* ⊕ g^*` of the dual
maps, read through the identifications `N^* × N'^* ≃ (N × N')^*` and `M^* × M'^* ≃ (M × M')^*` of
`Module.dualProdDualEquivDual` (`LinearMap.dualMap_prodMap_comp_dualProdDualEquivDual`). Hence the
kernel and cokernel of `(f ⊕ g)^*` split componentwise: `ker f^* × ker g^* ≃ ker (f ⊕ g)^*` by
`(φ, ψ) ↦ φ.coprod ψ` (`LinearMap.kerDualMapProdMapEquiv`), and
`coker f^* × coker g^* ≃ coker (f ⊕ g)^*` by `([θ], [θ']) ↦ [θ.coprod θ']`
(`LinearMap.cokerDualMapProdMapEquiv`).

Functionals and vectors on a product pair block-diagonally: pairing functionals on `V₁` followed by
functionals on `V₂` with vectors of `V₁` followed by vectors of `V₂` gives a matrix whose
determinant is the product of the determinants of the two diagonal blocks
(`TauCeti.det_pairing_append`).

For a reflexive vector space `V`, the functionals on `K × V^*` are the maps `(a, φ) ↦ c a + φ z`
with `c : K` and `z : V`. So a linear map into `K × V^*` is surjective exactly when none of them
except the trivial one vanishes on its image (`LinearMap.surjective_iff_forall_fst_snd_dual`).
-/

public section

noncomputable section

namespace LinearMap

section CommSemiring

variable {R : Type*} [CommSemiring R] {M N M' N' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N'] (f : M →ₗ[R] N) (g : M' →ₗ[R] N')

/-- The dual map of a direct sum is the direct sum of the dual maps, read through the
identifications `N^* × N'^* ≃ (N × N')^*` and `M^* × M'^* ≃ (M × M')^*` of
`Module.dualProdDualEquivDual`. -/
theorem dualMap_prodMap_comp_dualProdDualEquivDual :
    (f.prodMap g).dualMap ∘ₗ (Module.dualProdDualEquivDual R N N').toLinearMap =
      (Module.dualProdDualEquivDual R M M').toLinearMap ∘ₗ f.dualMap.prodMap g.dualMap :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- The kernel of `f^* ⊕ g^*`, split componentwise, is identified with the kernel of `(f ⊕ g)^*`
through `N^* × N'^* ≃ (N × N')^*`: the pair `(φ, ψ)` goes to `φ.coprod ψ`
(`LinearMap.coe_kerDualMapProdMapEquiv`). -/
def kerDualMapProdMapEquiv :
    (ker f.dualMap × ker g.dualMap) ≃ₗ[R] ker (f.prodMap g).dualMap :=
  (kerProdMapEquiv f.dualMap g.dualMap).symm.trans
    ((Module.dualProdDualEquivDual R N N').ofSubmodules _ _
      ((f.dualMap.prodMap g.dualMap).map_ker_eq_ker_of_comp_eq
        (Module.dualProdDualEquivDual R N N').surjective
        (Module.dualProdDualEquivDual R M M').injective
        (dualMap_prodMap_comp_dualProdDualEquivDual f g)))

/-- `LinearMap.kerDualMapProdMapEquiv` is the componentwise splitting of the kernel of
`f^* ⊕ g^*` followed by the restriction of `N^* × N'^* ≃ (N × N')^*` to kernels. -/
theorem kerDualMapProdMapEquiv_eq :
    kerDualMapProdMapEquiv f g = (kerProdMapEquiv f.dualMap g.dualMap).symm.trans
      ((Module.dualProdDualEquivDual R N N').ofSubmodules _ _
        ((f.dualMap.prodMap g.dualMap).map_ker_eq_ker_of_comp_eq
          (Module.dualProdDualEquivDual R N N').surjective
          (Module.dualProdDualEquivDual R M M').injective
          (dualMap_prodMap_comp_dualProdDualEquivDual f g))) :=
  (rfl)

/-- `LinearMap.kerDualMapProdMapEquiv` sends `(φ, ψ)` to `φ.coprod ψ`. -/
@[simp]
theorem coe_kerDualMapProdMapEquiv (x : ker f.dualMap × ker g.dualMap) :
    (kerDualMapProdMapEquiv f g x : Module.Dual R (N × N')) =
      (x.1 : Module.Dual R N).coprod x.2 := by
  simp [kerDualMapProdMapEquiv]

/-- The first component of `(LinearMap.kerDualMapProdMapEquiv f g).symm Φ` is the restriction
`Φ ∘ inl` of `Φ` to `N`. -/
@[simp]
theorem coe_kerDualMapProdMapEquiv_symm_apply_fst (Φ : ker (f.prodMap g).dualMap) :
    (((kerDualMapProdMapEquiv f g).symm Φ).1 : Module.Dual R N) =
      (Φ : Module.Dual R (N × N')) ∘ₗ inl R N N' := by
  conv_rhs => rw [← (kerDualMapProdMapEquiv f g).apply_symm_apply Φ]
  rw [coe_kerDualMapProdMapEquiv, coprod_inl]

/-- The second component of `(LinearMap.kerDualMapProdMapEquiv f g).symm Φ` is the restriction
`Φ ∘ inr` of `Φ` to `N'`. -/
@[simp]
theorem coe_kerDualMapProdMapEquiv_symm_apply_snd (Φ : ker (f.prodMap g).dualMap) :
    (((kerDualMapProdMapEquiv f g).symm Φ).2 : Module.Dual R N') =
      (Φ : Module.Dual R (N × N')) ∘ₗ inr R N N' := by
  conv_rhs => rw [← (kerDualMapProdMapEquiv f g).apply_symm_apply Φ]
  rw [coe_kerDualMapProdMapEquiv, coprod_inr]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {M N M' N' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N'] (f : M →ₗ[R] N) (g : M' →ₗ[R] N')

/-- The cokernel of `f^* ⊕ g^*`, split componentwise, is identified with the cokernel of
`(f ⊕ g)^*` through `M^* × M'^* ≃ (M × M')^*`: the pair `([θ], [θ'])` goes to `[θ.coprod θ']`
(`LinearMap.cokerDualMapProdMapEquiv_mk`). -/
def cokerDualMapProdMapEquiv :
    ((Module.Dual R M ⧸ range f.dualMap) × (Module.Dual R M' ⧸ range g.dualMap)) ≃ₗ[R]
      Module.Dual R (M × M') ⧸ range (f.prodMap g).dualMap :=
  (cokerProdMapEquiv f.dualMap g.dualMap).symm.trans
    (Submodule.Quotient.equiv _ _ (Module.dualProdDualEquivDual R M M')
      ((f.dualMap.prodMap g.dualMap).map_range_eq_range_of_comp_eq
        (Module.dualProdDualEquivDual R N N').surjective
        (dualMap_prodMap_comp_dualProdDualEquivDual f g)))

/-- `LinearMap.cokerDualMapProdMapEquiv` is the componentwise splitting of the cokernel of
`f^* ⊕ g^*` followed by the map of cokernels induced by `M^* × M'^* ≃ (M × M')^*`. -/
theorem cokerDualMapProdMapEquiv_eq :
    cokerDualMapProdMapEquiv f g = (cokerProdMapEquiv f.dualMap g.dualMap).symm.trans
      (Submodule.Quotient.equiv _ _ (Module.dualProdDualEquivDual R M M')
        ((f.dualMap.prodMap g.dualMap).map_range_eq_range_of_comp_eq
          (Module.dualProdDualEquivDual R N N').surjective
          (dualMap_prodMap_comp_dualProdDualEquivDual f g))) :=
  (rfl)

/-- `LinearMap.cokerDualMapProdMapEquiv` sends `([θ], [θ'])` to `[θ.coprod θ']`. -/
@[simp]
theorem cokerDualMapProdMapEquiv_mk (θ : Module.Dual R M) (θ' : Module.Dual R M') :
    cokerDualMapProdMapEquiv f g
        ((Submodule.Quotient.mk θ : Module.Dual R M ⧸ range f.dualMap),
          (Submodule.Quotient.mk θ' : Module.Dual R M' ⧸ range g.dualMap)) =
      Submodule.Quotient.mk (θ.coprod θ') := by
  simp only [cokerDualMapProdMapEquiv, LinearEquiv.trans_apply, cokerProdMapEquiv_symm_mk,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  simp

/-- `(LinearMap.cokerDualMapProdMapEquiv f g).symm` sends `[Φ]` to the pair `([Φ ∘ inl], [Φ ∘ inr])`
of the classes of the restrictions of `Φ` to `M` and to `M'`. -/
@[simp]
theorem cokerDualMapProdMapEquiv_symm_mk (Φ : Module.Dual R (M × M')) :
    (cokerDualMapProdMapEquiv f g).symm (Submodule.Quotient.mk Φ) =
      ((Submodule.Quotient.mk (Φ ∘ₗ inl R M M') : Module.Dual R M ⧸ range f.dualMap),
        (Submodule.Quotient.mk (Φ ∘ₗ inr R M M') : Module.Dual R M' ⧸ range g.dualMap)) := by
  rw [LinearEquiv.symm_apply_eq, cokerDualMapProdMapEquiv_mk, coprod_comp_inl_inr]

end CommRing

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.IsReflexive K V]
  [AddCommGroup W] [Module K W]

/-- A linear map `T` into `K × V^*`, for a reflexive `V`, is surjective exactly when no functional
`(a, φ) ↦ c a + φ z` except the trivial one vanishes on its image. -/
theorem surjective_iff_forall_fst_snd_dual (T : W →ₗ[K] K × Module.Dual K V) :
    Function.Surjective T ↔
      ∀ (c : K) (z : V), (∀ w, c * (T w).1 + (T w).2 z = 0) → c = 0 ∧ z = 0 := by
  refine ⟨fun hT c z h ↦ ?_, fun h ↦ dualMap_injective_iff.1 <|
    (injective_iff_map_eq_zero T.dualMap).2 fun ψ hψ ↦ ?_⟩
  · replace h (p : K × Module.Dual K V) : c * p.1 + p.2 z = 0 := by
      obtain ⟨w, rfl⟩ := hT p
      exact h w
    exact ⟨by simpa using h (1, 0),
      (Module.forall_dual_apply_eq_zero_iff K z).1 fun φ ↦ by simpa using h (0, φ)⟩
  · -- Since `V` is reflexive, `ψ` is the functional of `c = ψ (1, 0)` and some `z`.
    obtain ⟨z, hz⟩ := (Module.evalEquiv K V).surjective (ψ ∘ₗ inr K K _)
    have hψz (p : K × Module.Dual K V) : ψ p = ψ (1, 0) * p.1 + p.2 z := by
      have hφ : p.2 z = ψ (0, p.2) := LinearMap.congr_fun hz p.2
      rw [hφ, mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    obtain ⟨hc, rfl⟩ := h (ψ (1, 0)) z fun w ↦ (hψz (T w)).symm.trans (LinearMap.congr_fun hψ w)
    exact LinearMap.ext fun p ↦ by rw [hψz, hc]; simp

end Field

end LinearMap

namespace TauCeti

variable {R : Type*} [CommRing R] {V₁ V₂ W : Type*} [AddCommMonoid V₁] [Module R V₁]
  [AddCommMonoid V₂] [Module R V₂] [AddCommMonoid W] [Module R W]

/-- The determinant of the pairing matrix of block families. Pairing the functionals `φ` on `V₁`
followed by `ψ` on `V₂` with the vectors `u` of `V₁` followed by `w` of `V₂`, through
identifications `e` of `V₁ × V₂` with `W` and `σ` of `V₁^* × V₂^*` with `W^*` compatible with the
two pairings, gives a block-diagonal matrix, of determinant `det (φⱼ uᵢ) * det (ψⱼ wᵢ)`. The
lengths of the families of functionals and of vectors agree only propositionally (`ha`, `hb`, `h`),
as they do when they are dimensions of `V^*` and of `V`. -/
theorem det_pairing_append {a b a' b' : ℕ} (ha : a' = a) (hb : b' = b)
    (h : a' + b' = a + b) (e : (V₁ × V₂) ≃ₗ[R] W)
    (σ : (Module.Dual R V₁ × Module.Dual R V₂) ≃ₗ[R] Module.Dual R W)
    (hσ : ∀ φ ψ x, σ (φ, ψ) (e x) = φ x.1 + ψ x.2) (φ : Fin a → Module.Dual R V₁)
    (ψ : Fin b → Module.Dual R V₂) (u : Fin a' → V₁) (w : Fin b' → V₂) :
    (Matrix.of fun i j ↦
        (σ ∘ Fin.append (LinearMap.inl R _ _ ∘ φ) (LinearMap.inr R _ _ ∘ ψ)) (Fin.cast h j)
          ((e ∘ Fin.append (LinearMap.inl R V₁ V₂ ∘ u) (LinearMap.inr R V₁ V₂ ∘ w)) i)).det =
      (Matrix.of fun i j ↦ φ (Fin.cast ha j) (u i)).det *
        (Matrix.of fun i j ↦ ψ (Fin.cast hb j) (w i)).det := by
  subst ha hb
  rw [← Matrix.det_fromBlocks_zero₂₁ _ 0, ← Matrix.det_reindex_self finSumFinEquiv]
  congr 1
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [hσ]

end TauCeti
