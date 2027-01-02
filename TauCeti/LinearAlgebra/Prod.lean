/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Product linear maps

Mathlib builds the product `e₁.prodCongr e₂` of two linear equivalences, acting on `M₁ × M₂`
componentwise. This file identifies which automorphisms of `M₁ × M₂` arise this way or as a
block triangular `skewProd` automorphism, collects kernel, image, and surjectivity lemmas for
`LinearMap.prod`, `LinearMap.coprod`, and `LinearMap.prodMap`, and records that scalar
multiplication on a product of modules, read as a linear map over the base of a scalar tower, is
the product map of the two scalar multiplications.

Related specialized topics live in submodules under `TauCeti/LinearAlgebra/Prod/` and
`TauCeti/LinearAlgebra/Determinant/`: determinants (`Determinant.Prod`), shears and block upper
triangular maps (`Prod.Shear`), graphs (`Prod.Graph`), the diagonal/antidiagonal splitting
(`Prod.Diagonal`), pair difference-and-sum coordinates (`Prod.SubAdd`), and fibre products
(`Prod.FiberProduct`).

The characterization of `prodCongr` needs only containment: an automorphism `g` of `M₁ × M₂` that
maps `M₁ × 0` into `M₁ × 0` and `0 × M₂` into `0 × M₂` already acts componentwise, and each
component is then bijective because `g` is. No finiteness is used, so no separate hypothesis on
`g⁻¹` is needed. This is what identifies the image of the orthogonal group of an orthogonal sum of
quadratic forms with the subgroup preserving both summands.

## Main results

* `LinearMap.snd_apply_inr_leftInverse`: if `B ∘ A = id` and `B` maps `E' × 0` into `E × 0`,
  the normal block of `B` is a left inverse of the normal block of `A`.

* `LinearEquiv.complementExchange`: exchange the two complements of a common factor
  after taking products with the opposite splitting targets.
* `LinearEquiv.prodAssoc_symm_apply`: the inverse of the reassociation of a triple product
  regroups `(x, y, z)` as `((x, y), z)`.
* `LinearEquiv.prodCongr_inj`: products of linear equivalences are equal exactly when their
  factors are.
* `LinearEquiv.exists_prodCongr_eq_iff`: an automorphism of `M₁ × M₂` is `e₁.prodCongr e₂` for
  automorphisms `e₁` of `M₁` and `e₂` of `M₂` exactly when it maps each factor into itself.
* `LinearEquiv.equivFstOfApplyMemIff`, `LinearEquiv.equivSndOfApplyMemIff`: a linear
  equivalence `e : M₁ × M₂ ≃ M` that maps exactly the vectors with vanishing second (resp. first)
  coordinate into a submodule `p` restricts to an isomorphism `M₁ ≃ p` (resp. `M₂ ≃ p`).
* `Module.Basis.map_prodAssoc_prod`: reassociating a triple product carries the ordered product
  basis `(b × c) × d` to `b × (c × d)`, up to relabelling the index.
* `LinearEquiv.nonempty_linearEquiv_of_isUnit_snd_comp_inr`: a linear equivalence `M × P ≃ N × P`
  whose lower-right block is invertible gives `M ≃ N`.
* `LinearMap.coprod_comp_prodComm`: precomposing `f.coprod g` with the exchange of factors gives
  `g.coprod f`, the linear version of `ContinuousLinearMap.coprod_comp_prodComm`.
* `LinearMap.surjective_coprod_iff`, `LinearMap.surjective_coprod_neg_iff`: `f.coprod g` and
  `f.coprod (-g)` are surjective if and only if `range f ⊔ range g = ⊤`;
  `LinearMap.surjective_coprod_of_surjective_left`: `f.coprod g` is onto when `f` is.
* `LinearMap.prodMap_inj`: products of linear maps are equal exactly when their factors are.
* `LinearMap.prodMap_eq_zero_iff`: a product of linear maps vanishes exactly when both factors do.
* `LinearMap.prodMap_sub`: the product of differences is the difference of products.
* `Submodule.prod_le_prod_iff`: `p.prod q ≤ p'.prod q'` exactly when `p ≤ p'` and `q ≤ q'`.
* `LinearMap.injective_prodMap`, `LinearMap.surjective_prodMap`: a product of injective, resp.
  surjective, linear maps is injective, resp. surjective, stated for the coercion of
  `f.prodMap g`.
* `LinearMap.bijective_prod_prodMap_iff`: the direct sum of two augmented maps is bijective
  exactly when both are.
* `LinearMap.surjective_of_surjective_prod_right`: the second component of a surjective map
  `(f, g)` to a product is surjective.
* `LinearMap.prodMap_comp_append`: `f.prodMap g` sends an appended family of vectors of the two
  factors to the appended family of their images.
* `LinearMap.kerProdMapEquiv`: the kernel of `f.prodMap g` is `ker f × ker g`.
* `LinearMap.kerProdMapEquivOfInjective`: for injective `f`, the kernel of `f.prodMap g` is the
  kernel of `g`.
* `LinearMap.finite_ker_prodMap`, `LinearMap.finrank_ker_prodMap`: the kernel of `f.prodMap g` is
  finite when those of `f` and `g` are, with the summed rank.
* `LinearMap.surjective_coprod_of_comp_left`, `LinearMap.surjective_coprod_of_comp_right`:
  surjectivity of `f.coprod g` survives removing a precomposition from either map.
* `LinearMap.injective_domRestrict_of_injective_prod`,
  `LinearMap.bijective_domRestrict_of_bijective_prod`: when the augmented map `f.prod g` is
  injective or bijective, `g` is injective or bijective on the kernel of `f`.
  Consequently the kernel of `f` is finite when the target of `g` is Noetherian
  (`LinearMap.finite_ker_of_injective_prod`), and the cokernel of `f` is zero
  (`LinearMap.subsingleton_quotient_range_of_surjective_prod`).
* `LinearMap.injective_prod_iff`, `LinearMap.surjective_prod_iff`, `LinearMap.bijective_prod_iff`:
  over a ring these are criteria: `f.prod g` is injective, onto or bijective exactly when `f` is
  onto (for the last two) and `g` is injective, onto or bijective on the kernel of `f`.
* `LinearMap.bijective_prod_iff_of_kerCokerEquiv`: isomorphisms of the kernels and the cokernels of
  `f` and `f'`, compatible with `g` and `g'`, preserve bijectivity of the augmented maps; following
  `g` by a linear equivalence does too (`LinearMap.bijective_prod_comp_iff`).
* `LinearMap.injective_prod_of_finrank_ker_eq_one`: a linear form not vanishing on the
  one-dimensional kernel of `g` completes `g` to an injective map `(l, g)`.
* `LinearMap.injective_coprod_subtype_of_leftInverse`: for a section `j` of `P` and a submodule
  `Q` on which `P` vanishes, `(m, q) ↦ j m + q` is injective.
* `LinearMap.kerEquivKerIdProdMap`: the kernel of `g` is the kernel of `id × g`, embedded in the
  second factor. The kernel of `(id × g) ∘ A` grows with the kernel of `g`
  (`LinearMap.ker_id_prodMap_comp_mono`), and a vector on which `f ∘ snd ∘ A` does not vanish
  lies outside the kernel of `(id × (f, g)) ∘ A`
  (`LinearMap.notMem_range_inclusion_ker_id_prodMap_comp`).
* `LinearMap.snd_snd_apply_eq_mul`: a linear map `E × F × R → E' × F' × R` carrying the
  hyperplane `z = 0` into itself multiplies the `z` coordinate by that of the image of `(0, 0, 1)`.
* `LinearMap.map_eq_fst_smul_add`: a linear map out of `R × V` splits along `(1, v)`, sending
  `(a, x)` to `a • ζ (1, v) + ζ (0, x - a • v)`.
* `LinearMap.apply_eq_smul_add_smul_add_smul`: a linear map out of `R × R × R` sends
  `(x, y, z)` to `x • L (1, 0, 0) + y • L (0, 1, 0) + z • L (0, 0, 1)`.
* `LinearMap.axes_of_commute_neg_snd`: a linear endomorphism of `R × R × R` preserving the third
  coordinate and commuting with `(x, y, z) ↦ (x, -y, 0)` preserves the first two coordinate axes
  and fixes the third basis vector.
* `TauCeti.LinearMap.lsmul_restrictScalars_prodMap`: multiplication by a scalar on a product of
  modules, read over the base of a scalar tower, is the product map of the two multiplications.
* `LinearMap.range_comp_eq_top_and_disjoint_ker`: eliminating the first coordinate of an onto
  map `A : K × E → C` along a linear form normalizing `A (1, 0)`, then projecting away the line of
  `A (1, 0)`, leaves an onto map `E → C'` whose kernel meets any `W₀` on whose product with `K`
  the map `A` is injective only in `0`.
-/

public section

namespace LinearEquiv

section Semiring

variable {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂]

/-- Products of linear equivalences are equal exactly when their factors are. -/
@[simp]
theorem prodCongr_inj {M₃ M₄ : Type*} [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄]
    [Module R M₄] {e₁ e₁' : M₁ ≃ₗ[R] M₃} {e₂ e₂' : M₂ ≃ₗ[R] M₄} :
    e₁.prodCongr e₂ = e₁'.prodCongr e₂' ↔ e₁ = e₁' ∧ e₂ = e₂' := by
  refine ⟨fun h ↦ ⟨ext fun m ↦ ?_, ext fun m ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · simpa using congrArg Prod.fst (DFunLike.congr_fun h (m, 0))
  · simpa using congrArg Prod.snd (DFunLike.congr_fun h (0, m))

/-- A linear automorphism of `M₁ × M₂` is a product `e₁.prodCongr e₂` of automorphisms of the
factors exactly when it maps `M₁ × 0` into `M₁ × 0` and `0 × M₂` into `0 × M₂`. -/
theorem exists_prodCongr_eq_iff {g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂} :
    (∃ (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂), e₁.prodCongr e₂ = g) ↔
      (∀ m₁, (g (m₁, 0)).2 = 0) ∧ ∀ m₂, (g (0, m₂)).1 = 0 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro ⟨e₁, e₂, rfl⟩
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  -- Preserving both factors makes `g` act componentwise.
  have hg (x : M₁ × M₂) : g x = ((g (x.1, 0)).1, (g (0, x.2)).2) := by
    conv_lhs => rw [← Prod.fst_add_snd x, map_add]
    ext <;> simp [h₁, h₂]
  have hb₁ : Function.Bijective
      (LinearMap.fst R M₁ M₂ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inl R M₁ M₂) := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨(g.symm (y, 0)).1, ?_⟩⟩
    · have : g (a, 0) = g (b, 0) := Prod.ext hab (by rw [h₁, h₁])
      simpa using g.injective this
    · simpa using (congrArg Prod.fst (hg (g.symm (y, 0)))).symm
  have hb₂ : Function.Bijective
      (LinearMap.snd R M₁ M₂ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inr R M₁ M₂) := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨(g.symm (0, y)).2, ?_⟩⟩
    · have : g (0, a) = g (0, b) := Prod.ext (by rw [h₂, h₂]) hab
      simpa using g.injective this
    · simpa using (congrArg Prod.snd (hg (g.symm (0, y)))).symm
  refine ⟨ofBijective _ hb₁, ofBijective _ hb₂, ?_⟩
  ext x <;> simp [hg x]

/-- A product `e₁.prodCongr e₂` of automorphisms maps `M₁ × 0` onto itself. -/
theorem map_range_inl_prodCongr (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) :
    (LinearMap.range (LinearMap.inl R M₁ M₂)).map (e₁.prodCongr e₂ : (M₁ × M₂) →ₗ[R] M₁ × M₂) =
      LinearMap.range (LinearMap.inl R M₁ M₂) := by
  rw [← LinearMap.range_comp, show (e₁.prodCongr e₂ : (M₁ × M₂) →ₗ[R] M₁ × M₂) ∘ₗ
    LinearMap.inl R M₁ M₂ = LinearMap.inl R M₁ M₂ ∘ₗ (e₁ : M₁ →ₗ[R] M₁) by ext <;> simp]
  exact range_comp e₁ _

/-- A product `e₁.prodCongr e₂` of automorphisms maps `0 × M₂` onto itself. -/
theorem map_range_inr_prodCongr (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) :
    (LinearMap.range (LinearMap.inr R M₁ M₂)).map (e₁.prodCongr e₂ : (M₁ × M₂) →ₗ[R] M₁ × M₂) =
      LinearMap.range (LinearMap.inr R M₁ M₂) := by
  rw [← LinearMap.range_comp, show (e₁.prodCongr e₂ : (M₁ × M₂) →ₗ[R] M₁ × M₂) ∘ₗ
    LinearMap.inr R M₁ M₂ = LinearMap.inr R M₁ M₂ ∘ₗ (e₂ : M₂ →ₗ[R] M₂) by ext <;> simp]
  exact range_comp e₂ _

/-- A linear automorphism of `M₁ × M₂` is block lower triangular,
`e₁.skewProd e₂ f : (x, y) ↦ (e₁ x, e₂ y + f x)` for automorphisms `e₁`, `e₂` of the factors,
exactly when it maps `0 × M₂` onto `0 × M₂`. -/
theorem exists_skewProd_eq_iff {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    {g : (M₁ × M₂) ≃ₗ[R] M₁ × M₂} :
    (∃ (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) (f : M₁ →ₗ[R] M₂), e₁.skewProd e₂ f = g) ↔
      (LinearMap.range (LinearMap.inr R M₁ M₂)).map (g : (M₁ × M₂) →ₗ[R] M₁ × M₂) =
        LinearMap.range (LinearMap.inr R M₁ M₂) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨e₁, e₂, f, rfl⟩
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inr_apply, coe_toLinearMap,
      skewProd_apply, map_zero, add_zero, exists_exists_eq_and, Prod.mk.injEq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ ⟨y, hx, rfl⟩, fun ⟨_, hx, hy⟩ ↦
      ⟨e₂.symm y, hx, by simp [← hy]⟩⟩
  have hmem (y : M₂) : g (0, y) ∈ LinearMap.range (LinearMap.inr R M₁ M₂) :=
    h ▸ Submodule.mem_map_of_mem ⟨y, rfl⟩
  have h₁ (y : M₂) : (g (0, y)).1 = 0 := by
    obtain ⟨z, hz⟩ := hmem y
    rw [← hz, LinearMap.inr_apply]
  have h₂ (y : M₂) : ∃ z, g (0, z) = (0, y) := by
    have : ((0, y) : M₁ × M₂) ∈ (LinearMap.range (LinearMap.inr R M₁ M₂)).map
        (g : (M₁ × M₂) →ₗ[R] M₁ × M₂) := h.symm ▸ ⟨y, rfl⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := this
    exact ⟨z, hz⟩
  -- The automorphism `g` is `(x, y) ↦ (a x, d y + c x)` for its three blocks.
  have hg (x : M₁ × M₂) : g x = ((g (x.1, 0)).1, (g (0, x.2)).2 + (g (x.1, 0)).2) := by
    conv_lhs => rw [← Prod.fst_add_snd x, map_add]
    ext <;> simp [h₁, add_comm]
  have hb₂ : Function.Bijective
      (LinearMap.snd R M₁ M₂ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inr R M₁ M₂) := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · have : g (0, a) = g (0, b) := Prod.ext (by rw [h₁, h₁]) hab
      simpa using g.injective this
    · obtain ⟨z, hz⟩ := h₂ y
      exact ⟨z, by simp [hz]⟩
  have hb₁ : Function.Bijective
      (LinearMap.fst R M₁ M₂ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inl R M₁ M₂) := by
    refine ⟨fun a b hab ↦ ?_, fun x ↦ ⟨(g.symm (x, 0)).1, ?_⟩⟩
    · -- `g (a, 0) - g (b, 0)` lies on `0 × M₂`, which is the image of `0 × M₂`.
      obtain ⟨z, hz⟩ := h₂ ((g (a, 0)).2 - (g (b, 0)).2)
      have : g (a, 0) = g (b, z) := by
        rw [show ((b, z) : M₁ × M₂) = (b, 0) + (0, z) by simp, map_add, hz]
        ext
        · simpa using hab
        · simp
      simpa using congrArg Prod.fst (g.injective this)
    · simpa using (congrArg Prod.fst (hg (g.symm (x, 0)))).symm
  refine ⟨ofBijective _ hb₁, ofBijective _ hb₂,
    LinearMap.snd R M₁ M₂ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inl R M₁ M₂, ?_⟩
  ext x <;> simp [hg x, skewProd_apply]

/-- The inverse of the reassociation `(M₁ × M₂) × M₃ ≃ M₁ × (M₂ × M₃)` regroups `(x, y, z)` as
`((x, y), z)`. -/
@[simp]
theorem prodAssoc_symm_apply {M₃ : Type*} [AddCommMonoid M₃] [Module R M₃] (x : M₁ × M₂ × M₃) :
    (prodAssoc R M₁ M₂ M₃).symm x = ((x.1, x.2.1), x.2.2) :=
  rfl

section ApplyMemIff

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- The isomorphism from `M₁` onto a submodule `p` induced by `e : M₁ × M₂ ≃ M` when `e` maps
exactly the vectors with vanishing second coordinate into `p`. -/
def equivFstOfApplyMemIff (e : (M₁ × M₂) ≃ₗ[R] M) (p : Submodule R M)
    (hp : ∀ x, e x ∈ p ↔ x.2 = 0) : M₁ ≃ₗ[R] p where
  toFun a := ⟨e (a, 0), (hp (a, 0)).2 rfl⟩
  invFun v := (e.symm v).1
  map_add' a a' := Subtype.ext <| by
    rw [Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]
  map_smul' c a := Subtype.ext <| by
    rw [Submodule.coe_smul, ← map_smul, Prod.smul_mk, smul_zero, RingHom.id_apply]
  left_inv a := by simp
  right_inv v := Subtype.ext <| by
    have h2 : (e.symm v).2 = 0 := (hp _).1 (by simp)
    have hx : ((e.symm v).1, (0 : M₂)) = e.symm v := Prod.ext rfl h2.symm
    exact (congrArg e hx).trans (e.apply_symm_apply v)

@[simp]
theorem coe_equivFstOfApplyMemIff_apply (e : (M₁ × M₂) ≃ₗ[R] M) (p : Submodule R M)
    (hp : ∀ x, e x ∈ p ↔ x.2 = 0) (a : M₁) : (e.equivFstOfApplyMemIff p hp a : M) = e (a, 0) :=
  (rfl)

@[simp]
theorem equivFstOfApplyMemIff_symm_apply (e : (M₁ × M₂) ≃ₗ[R] M) (p : Submodule R M)
    (hp : ∀ x, e x ∈ p ↔ x.2 = 0) (v : p) : (e.equivFstOfApplyMemIff p hp).symm v = (e.symm v).1 :=
  (rfl)

/-- The isomorphism from `M₂` onto a submodule `p` induced by `e : M₁ × M₂ ≃ M` when `e` maps
exactly the vectors with vanishing first coordinate into `p`. -/
def equivSndOfApplyMemIff (e : (M₁ × M₂) ≃ₗ[R] M) (p : Submodule R M)
    (hp : ∀ x, e x ∈ p ↔ x.1 = 0) : M₂ ≃ₗ[R] p :=
  ((prodComm R M₂ M₁).trans e).equivFstOfApplyMemIff p fun y ↦ hp (y.2, y.1)

@[simp]
theorem coe_equivSndOfApplyMemIff_apply (e : (M₁ × M₂) ≃ₗ[R] M) (p : Submodule R M)
    (hp : ∀ x, e x ∈ p ↔ x.1 = 0) (b : M₂) : (e.equivSndOfApplyMemIff p hp b : M) = e (0, b) :=
  (rfl)

@[simp]
theorem equivSndOfApplyMemIff_symm_apply (e : (M₁ × M₂) ≃ₗ[R] M) (p : Submodule R M)
    (hp : ∀ x, e x ∈ p ↔ x.1 = 0) (v : p) : (e.equivSndOfApplyMemIff p hp).symm v = (e.symm v).2 :=
  (rfl)

end ApplyMemIff

variable {S M N P U T : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    [AddCommMonoid P] [Module S P] [AddCommMonoid U] [Module S U]
    [AddCommMonoid T] [Module S T]

/-- The linear exchange induced by the two splittings `eA` and `eC`: unpack the second
summand using `eC.symm` and apply `eA` to the common summand and the original first summand. -/
def complementExchange (eA : (M × N) ≃ₗ[S] U) (eC : (M × P) ≃ₗ[S] T) : (N × T) ≃ₗ[S] P × U :=
  (LinearEquiv.refl S N).prodCongr eC.symm ≪≫ₗ
    (LinearEquiv.prodAssoc S N M P).symm ≪≫ₗ
    (LinearEquiv.prodComm S N M).prodCongr (LinearEquiv.refl S P) ≪≫ₗ
    eA.prodCongr (LinearEquiv.refl S P) ≪≫ₗ
    LinearEquiv.prodComm S U P

/-- The forward exchange unpacks `eC.symm` and applies `eA` to the common summand. -/
@[simp]
theorem complementExchange_apply
    (eA : (M × N) ≃ₗ[S] U) (eC : (M × P) ≃ₗ[S] T) (p : N × T) :
    eA.complementExchange eC p = ((eC.symm p.2).2, eA ((eC.symm p.2).1, p.1)) := by rfl

/-- Reversing the exchange swaps the roles of the two splittings. -/
@[simp]
theorem complementExchange_symm
    (eA : (M × N) ≃ₗ[S] U) (eC : (M × P) ≃ₗ[S] T) :
    (eA.complementExchange eC).symm = eC.complementExchange eA := by
  apply LinearEquiv.ext
  rintro ⟨c, u⟩
  rw [symm_apply_eq]
  simp only [complementExchange_apply, symm_apply_apply, Prod.mk.eta, apply_symm_apply]

end Semiring

section Cancellation

variable {A : Type*} [Semiring A] {M N : Type*} [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module A N] {P : Type*} [AddCommGroup P] [Module A P]

/-- **Cancellation from an invertible lower-right block.** A linear equivalence `M × P ≃ N × P`
whose lower-right block `P → P` is invertible induces a linear equivalence `M ≃ N`. -/
theorem nonempty_linearEquiv_of_isUnit_snd_comp_inr (e₁ : (M × P) ≃ₗ[A] (N × P))
    (he₁ : IsUnit ((LinearMap.snd A N P).comp
      ((e₁ : (M × P) →ₗ[A] (N × P)).comp (LinearMap.inr A M P)))) :
    Nonempty (M ≃ₗ[A] N) := by
  -- Clear the lower-left block. The resulting triangular equivalence restricts to an
  -- equivalence on pairs with second coordinate zero, so no subtraction in `M` or `N` is needed.
  let c₁ : M →ₗ[A] P := (LinearMap.snd A N P).comp
    ((e₁ : (M × P) →ₗ[A] (N × P)).comp (LinearMap.inl A M P))
  let d₁ : Module.End A P := (LinearMap.snd A N P).comp
    ((e₁ : (M × P) →ₗ[A] (N × P)).comp (LinearMap.inr A M P))
  let ed : P ≃ₗ[A] P := LinearEquiv.ofBijective d₁ ((Module.End.isUnit_iff d₁).mp he₁)
  let sourceShear : (M × P) ≃ₗ[A] (M × P) :=
    (LinearEquiv.refl A M).skewProd (LinearEquiv.refl A P)
      (-((ed.symm : P →ₗ[A] P).comp c₁))
  let triangular := sourceShear.trans e₁
  let s : M →ₗ[A] N := (LinearMap.fst A N P).comp
    ((triangular : (M × P) →ₗ[A] (N × P)).comp (LinearMap.inl A M P))
  have he₁_snd (m : M) (p : P) : (e₁ (m, p)).2 = c₁ m + d₁ p := by
    rw [← Prod.fst_add_snd (m, p), map_add]
    rfl
  have htriangular (m : M) (p : P) : (triangular (m, p)).2 = d₁ p := by
    simp only [triangular, sourceShear, LinearEquiv.trans_apply,
      LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, LinearMap.neg_apply,
      LinearMap.comp_apply]
    rw [he₁_snd]
    have hd_inv (x : P) : d₁ (ed.symm x) = x := ed.apply_symm_apply x
    simp [hd_inv]
  have hs_injective : Function.Injective s := by
    intro m m' hmm'
    have hpair : triangular (m, 0) = triangular (m', 0) := by
      apply Prod.ext
      · exact hmm'
      · rw [htriangular, htriangular]
    exact congrArg Prod.fst (triangular.injective hpair)
  have hs_surjective : Function.Surjective s := by
    intro n
    obtain ⟨⟨m, p⟩, hmp⟩ := triangular.surjective (n, 0)
    have hp : d₁ p = 0 := by simpa only [htriangular] using congrArg Prod.snd hmp
    have hp : p = 0 := ed.injective (hp.trans ed.map_zero.symm)
    subst p
    exact ⟨m, congrArg Prod.fst hmp⟩
  exact ⟨LinearEquiv.ofBijective s ⟨hs_injective, hs_surjective⟩⟩

end Cancellation

end LinearEquiv

namespace LinearMap

section Semiring

variable {R M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- Precomposing a map on a product with the exchange of the factors exchanges its components. -/
theorem coprod_comp_prodComm (f : M₁ →ₗ[R] M₃) (g : M₂ →ₗ[R] M₃) :
    f.coprod g ∘ₗ (LinearEquiv.prodComm R M₂ M₁).toLinearMap = g.coprod f := by ext <;> simp

/-- The coproduct `(x, y) ↦ f x + g y` of two linear maps is surjective if and only if their ranges
together span the codomain. -/
theorem surjective_coprod_iff (f : M₁ →ₗ[R] M₃) (g : M₂ →ₗ[R] M₃) :
    Function.Surjective (f.coprod g) ↔ range f ⊔ range g = ⊤ := by
  rw [← range_eq_top, range_coprod]

/-- If `f` is onto, so is the coproduct `(x, y) ↦ f x + g y` for every `g`. -/
theorem surjective_coprod_of_surjective_left (g : M₂ →ₗ[R] M₃) {f : M₁ →ₗ[R] M₃}
    (hf : Function.Surjective f) : Function.Surjective (f.coprod g) := by
  intro z
  obtain ⟨x, rfl⟩ := hf z
  exact ⟨(x, 0), by simp⟩

variable {M₄ : Type*} [AddCommMonoid M₄] [Module R M₄]

/-- Two componentwise products of linear maps agree exactly when their factors do. -/
@[simp]
theorem prodMap_inj {f f' : M₁ →ₗ[R] M₃} {g g' : M₂ →ₗ[R] M₄} :
    f.prodMap g = f'.prodMap g' ↔ f = f' ∧ g = g' := by
  refine ⟨fun h ↦ ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩,
    fun ⟨hf, hg⟩ ↦ hf ▸ hg ▸ rfl⟩
  · simpa using congrArg Prod.fst (LinearMap.congr_fun h (x, 0))
  · simpa using congrArg Prod.snd (LinearMap.congr_fun h (0, y))

/-- A componentwise product of linear maps vanishes exactly when both factors do. -/
@[simp]
theorem prodMap_eq_zero_iff {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₄} :
    f.prodMap g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← prodMap_zero, prodMap_inj]

/-- A product of injective linear maps is injective, stated for the coercion of `f.prodMap g`. -/
theorem injective_prodMap {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₄} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (f.prodMap g) := hf.prodMap hg

/-- A product of surjective linear maps is surjective, stated for the coercion of
`f.prodMap g`. -/
theorem surjective_prodMap {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₄} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (f.prodMap g) := hf.prodMap hg

/-- **Augmented direct sums.** The direct sum `f.prodMap f'`, augmented by the direct sum of the
conditions `g.prodMap g'`, is bijective exactly when both augmented maps `f.prod g` and
`f'.prod g'` are. This is the binary form of `LinearMap.bijective_prod_piMap_iff`. -/
theorem bijective_prod_prodMap_iff {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (f : M₁ →ₗ[R] M₃) (f' : M₂ →ₗ[R] M₄) (g : M₁ →ₗ[R] V₁)
    (g' : M₂ →ₗ[R] V₂) :
    Function.Bijective ((f.prodMap f').prod (g.prodMap g')) ↔
      Function.Bijective (f.prod g) ∧ Function.Bijective (f'.prod g') := by
  have h : ⇑((f.prodMap f').prod (g.prodMap g')) =
      Equiv.prodProdProdComm M₃ V₁ M₄ V₂ ∘ Prod.map ⇑(f.prod g) ⇑(f'.prod g') := rfl
  rw [h, Equiv.comp_bijective, Prod.map_bijective]

/-- If `(f, g) : M₁ → M₂ × M₃` is surjective, then so is its second component `g`. -/
theorem surjective_of_surjective_prod_right {f : M₁ →ₗ[R] M₂} {g : M₁ →ₗ[R] M₃}
    (h : Function.Surjective (f.prod g)) : Function.Surjective g :=
  -- `g` is `snd ∘ₗ f.prod g` by definition (`LinearMap.snd_comp_prod` is proved by `rfl`).
  Prod.snd_surjective.comp h

/-- The product map `f × g` sends an appended family of vectors of the two factors to the appended
family of their images. -/
theorem prodMap_comp_append (f : M₁ →ₗ[R] M₃) (g : M₂ →ₗ[R] M₄) {m n : ℕ} (p : Fin m → M₁)
    (q : Fin n → M₂) :
    ⇑(f.prodMap g) ∘ Fin.append (inl R M₁ M₂ ∘ p) (inr R M₁ M₂ ∘ q) =
      Fin.append (inl R M₃ M₄ ∘ f ∘ p) (inr R M₃ M₄ ∘ g ∘ q) := by
  funext i
  induction i using Fin.addCases <;> simp

variable (f : M₁ →ₗ[R] M₃) (g : M₂ →ₗ[R] M₄)

/-- The kernel of `f.prodMap g` is `ker f × ker g`. -/
def kerProdMapEquiv : ker (f.prodMap g) ≃ₗ[R] ker f × ker g :=
  (LinearEquiv.ofEq _ _ (ker_prodMap f g)).trans (Submodule.prodEquiv _ _)

@[simp]
theorem coe_kerProdMapEquiv_apply_fst (x : ker (f.prodMap g)) :
    ((kerProdMapEquiv f g x).1 : M₁) = (x : M₁ × M₂).1 := (rfl)

@[simp]
theorem coe_kerProdMapEquiv_apply_snd (x : ker (f.prodMap g)) :
    ((kerProdMapEquiv f g x).2 : M₂) = (x : M₁ × M₂).2 := (rfl)

@[simp]
theorem coe_kerProdMapEquiv_symm_apply (x : ker f × ker g) :
    ((kerProdMapEquiv f g).symm x : M₁ × M₂) = ((x.1 : M₁), (x.2 : M₂)) := (rfl)

variable {f} in
/-- When `f` is injective, the kernel of `f.prodMap g` is the kernel of `g`, through the second
component, with inverse `x ↦ (0, x)`. -/
def kerProdMapEquivOfInjective (hf : Function.Injective f) : ker (f.prodMap g) ≃ₗ[R] ker g :=
  letI : Unique (ker f) :=
    { default := 0
      uniq := fun x ↦ Subtype.ext (hf ((mem_ker.1 x.property).trans (map_zero f).symm)) }
  (kerProdMapEquiv f g).trans LinearEquiv.uniqueProd

variable {f} in
@[simp]
theorem coe_kerProdMapEquivOfInjective_apply (hf : Function.Injective f) (x : ker (f.prodMap g)) :
    (kerProdMapEquivOfInjective g hf x : M₂) = (x : M₁ × M₂).2 :=
  (rfl)

variable {f} in
@[simp]
theorem coe_kerProdMapEquivOfInjective_symm_apply (hf : Function.Injective f) (x : ker g) :
    ((kerProdMapEquivOfInjective g hf).symm x : M₁ × M₂) = (0, (x : M₂)) :=
  (rfl)

variable {f g} in
/-- The kernel of `f.prodMap g` is `ker f × ker g`, so it is finite when they are. -/
instance finite_ker_prodMap [Module.Finite R (ker f)] [Module.Finite R (ker g)] :
    Module.Finite R (ker (f.prodMap g)) := .equiv (kerProdMapEquiv f g).symm

/-- The kernel of `f.prodMap g` has rank `finrank (ker f) + finrank (ker g)`. -/
@[simp]
theorem finrank_ker_prodMap [StrongRankCondition R] [Module.Free R (ker f)]
    [Module.Free R (ker g)] [Module.Finite R (ker f)] [Module.Finite R (ker g)] :
    Module.finrank R (ker (f.prodMap g)) = Module.finrank R (ker f) + Module.finrank R (ker g) := by
  rw [(kerProdMapEquiv f g).finrank_eq, Module.finrank_prod]

/-- If `(x, y) ↦ f (h x) + g y` is surjective, then so is `(x, y) ↦ f x + g y`. -/
theorem surjective_coprod_of_comp_left {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₃} {h : M₄ →ₗ[R] M₁}
    (H : Function.Surjective ((f ∘ₗ h).coprod g)) : Function.Surjective (f.coprod g) := fun y ↦ by
  obtain ⟨x, hx⟩ := H y
  exact ⟨h.prodMap LinearMap.id x, by simpa using hx⟩

/-- If `(x, y) ↦ f x + g (h y)` is surjective, then so is `(x, y) ↦ f x + g y`. -/
theorem surjective_coprod_of_comp_right {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₃} {h : M₄ →ₗ[R] M₂}
    (H : Function.Surjective (f.coprod (g ∘ₗ h))) : Function.Surjective (f.coprod g) := fun y ↦ by
  obtain ⟨x, hx⟩ := H y
  exact ⟨LinearMap.id.prodMap h x, by simpa using hx⟩

/-- If `f.prod g` is injective, `g` is injective on the kernel of `f`. -/
theorem injective_domRestrict_of_injective_prod {f : M₁ →ₗ[R] M₂} {g : M₁ →ₗ[R] M₃}
    (h : Function.Injective (f.prod g)) : Function.Injective (g.domRestrict (ker f)) :=
  fun x y hxy ↦ Subtype.ext (h (Prod.ext ((mem_ker.mp x.property).trans
      (mem_ker.mp y.property).symm) hxy))

/-- If `f.prod g` is bijective, `g` maps the kernel of `f` bijectively onto its target. -/
theorem bijective_domRestrict_of_bijective_prod {f : M₁ →ₗ[R] M₂} {g : M₁ →ₗ[R] M₃}
    (h : Function.Bijective (f.prod g)) : Function.Bijective (g.domRestrict (ker f)) :=
  ⟨injective_domRestrict_of_injective_prod h.1, fun v ↦
    let ⟨m, hm⟩ := h.2 (0, v)
    ⟨⟨m, congrArg Prod.fst hm⟩, congrArg Prod.snd hm⟩⟩

/-- Following the second component `g` of `f.prod g` by a linear equivalence `ψ` does not change
bijectivity of the augmented map. -/
theorem bijective_prod_comp_iff (f : M₁ →ₗ[R] M₂) (g : M₁ →ₗ[R] M₃) (ψ : M₃ ≃ₗ[R] M₄) :
    Function.Bijective (f.prod ((ψ : M₃ →ₗ[R] M₄) ∘ₗ g)) ↔ Function.Bijective (f.prod g) := by
  have : f.prod ((ψ : M₃ →ₗ[R] M₄) ∘ₗ g) =
      ((LinearEquiv.refl R M₂).prodCongr ψ : M₂ × M₃ →ₗ[R] M₂ × M₄) ∘ₗ f.prod g := by
    ext <;> simp
  rw [this, coe_comp, LinearEquiv.coe_toLinearMap]
  exact EquivLike.comp_bijective _ _

/-- If `f.prod g` is injective and the target of `g` is Noetherian, the kernel of `f` is finite. -/
theorem finite_ker_of_injective_prod [IsNoetherian R M₃] {f : M₁ →ₗ[R] M₂} {g : M₁ →ₗ[R] M₃}
    (h : Function.Injective (f.prod g)) : Module.Finite R (ker f) :=
  Module.Finite.of_injective _ (injective_domRestrict_of_injective_prod h)

end Semiring

/-- `LinearMap.prodMap` is additive for differences in both arguments together. -/
theorem prodMap_sub {R M₁ M₂ M₃ M₄ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄]
    [Module R M₄] (f₁ f₂ : M₁ →ₗ[R] M₃) (g₁ g₂ : M₂ →ₗ[R] M₄) :
    (f₁ - f₂).prodMap (g₁ - g₂) = f₁.prodMap g₁ - f₂.prodMap g₂ := by
  ext <;> simp

/-- The difference coproduct `(x, y) ↦ f x - g y` of two linear maps is surjective if and only if
their ranges together span the codomain. -/
theorem surjective_coprod_neg_iff {R M₁ M₂ M₃ : Type*} [Ring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₃) (g : M₂ →ₗ[R] M₃) :
    Function.Surjective (f.coprod (-g)) ↔ range f ⊔ range g = ⊤ := by
  rw [surjective_coprod_iff, range_neg]

/-- If `f.prod g` is onto, the cokernel of `f` is zero. -/
theorem subsingleton_quotient_range_of_surjective_prod {R M₁ M₂ M₃ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₁ →ₗ[R] M₃} (h : Function.Surjective (f.prod g)) :
    Subsingleton (M₂ ⧸ range f) :=
  -- `f` is `fst ∘ₗ f.prod g` by definition (`LinearMap.fst_comp_prod` is proved by `rfl`).
  Submodule.Quotient.subsingleton_iff.mpr (range_eq_top.mpr (Prod.fst_surjective.comp h))

section AugmentedRing

variable {R M₁ M₂ M₃ M₁' M₂' : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₁'] [Module R M₁']
  [AddCommGroup M₂'] [Module R M₂'] {f : M₁ →ₗ[R] M₂} {g : M₁ →ₗ[R] M₃}

/-- **Injectivity of an augmented map.** The augmented map `f.prod g` is injective exactly when `g`
is injective on the kernel of `f`. -/
theorem injective_prod_iff :
    Function.Injective (f.prod g) ↔ Function.Injective (g.domRestrict (ker f)) := by
  refine ⟨injective_domRestrict_of_injective_prod, fun hg x y hxy ↦ ?_⟩
  -- `x - y` lies in the kernel of `f` and is killed by `g`.
  have h₁ : f (x - y) = 0 := by simpa [sub_eq_zero] using congrArg Prod.fst hxy
  have h₂ : g.domRestrict (ker f) ⟨x - y, h₁⟩ = g.domRestrict (ker f) 0 := by
    simpa [sub_eq_zero] using congrArg Prod.snd hxy
  exact sub_eq_zero.1 (by simpa using congrArg Subtype.val (hg h₂))

/-- **Surjectivity of an augmented map.** The augmented map `f.prod g` is onto exactly when `f` is
onto and `g` maps the kernel of `f` onto its target. -/
theorem surjective_prod_iff :
    Function.Surjective (f.prod g) ↔
      Function.Surjective f ∧ Function.Surjective (g.domRestrict (ker f)) := by
  refine ⟨fun h ↦ ⟨Prod.fst_surjective.comp h, fun v ↦ ?_⟩, fun ⟨hf, hg⟩ ⟨n, v⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (0, v)
    exact ⟨⟨m, congrArg Prod.fst hm⟩, congrArg Prod.snd hm⟩
  · obtain ⟨m, rfl⟩ := hf n
    obtain ⟨⟨k, hk⟩, hkv⟩ := hg (v - g m)
    rw [domRestrict_apply] at hkv
    exact ⟨m + k, Prod.ext (by simp [mem_ker.1 hk]) (by simp [hkv])⟩

/-- **Bijectivity of an augmented map.** The augmented map `f.prod g` is bijective exactly when `f`
is onto and `g` maps the kernel of `f` bijectively onto its target. -/
theorem bijective_prod_iff :
    Function.Bijective (f.prod g) ↔
      Function.Surjective f ∧ Function.Bijective (g.domRestrict (ker f)) := by
  rw [Function.Bijective, injective_prod_iff, surjective_prod_iff, Function.Bijective]
  exact ⟨fun ⟨hi, hs, hs'⟩ ↦ ⟨hs, hi, hs'⟩, fun ⟨hs, hi, hs'⟩ ↦ ⟨hi, hs, hs'⟩⟩

/-- **Bijectivity of augmented maps is read off kernels and cokernels.** Let `e₁` and `e₂` be
isomorphisms of the kernels and of the cokernels of `f` and `f'`, with `e₁` compatible with the
conditions: `g' (e₁ k) = g k` on the kernel of `f`. Then `f.prod g` is bijective exactly when
`f'.prod g'` is. -/
theorem bijective_prod_iff_of_kerCokerEquiv {f' : M₁' →ₗ[R] M₂'} {g' : M₁' →ₗ[R] M₃}
    (e₁ : ker f ≃ₗ[R] ker f') (e₂ : (M₂ ⧸ range f) ≃ₗ[R] M₂' ⧸ range f')
    (hg : ∀ k, g' (e₁ k) = g k) :
    Function.Bijective (f.prod g) ↔ Function.Bijective (f'.prod g') := by
  have hs : Function.Surjective f ↔ Function.Surjective f' := by
    rw [← range_eq_top, ← range_eq_top, ← Submodule.Quotient.subsingleton_iff,
      ← Submodule.Quotient.subsingleton_iff]
    exact e₂.toEquiv.subsingleton_congr
  have hd : g.domRestrict (ker f) = g'.domRestrict (ker f') ∘ₗ e₁.toLinearMap :=
    LinearMap.ext fun k ↦ (hg k).symm
  rw [bijective_prod_iff, bijective_prod_iff, hs, hd, coe_comp, LinearEquiv.coe_toLinearMap,
    Function.Bijective.of_comp_iff _ e₁.bijective]

end AugmentedRing

/-- A linear form `l` not vanishing on a vector `v` of the one-dimensional kernel of `g` completes
`g` to an injective map `(l, g)`. -/
theorem injective_prod_of_finrank_ker_eq_one {K V W : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {l : V →ₗ[K] K} {g : V →ₗ[K] W}
    (hg : Module.finrank K (ker g) = 1) {v : V} (hv : v ∈ ker g) (hl : l v ≠ 0) :
    Function.Injective (l.prod g) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨hw₁, hw₂⟩ := Prod.mk_eq_zero.1 hw
  have hv0 : (⟨v, hv⟩ : ker g) ≠ 0 := fun h ↦ hl (by rw [(Submodule.mk_eq_zero _ hv).1 h, map_zero])
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv0).1 hg ⟨w, mem_ker.2 hw₂⟩
  have hw' : w = a • v := (congrArg Subtype.val ha).symm
  rw [hw', map_smul, smul_eq_mul] at hw₁
  rw [hw', (mul_eq_zero.1 hw₁).resolve_right hl, zero_smul]

/-- If `j` is a section of `P` and `P` vanishes on `Q`, then `(m, q) ↦ j m + q` is injective. -/
theorem injective_coprod_subtype_of_leftInverse {R M L : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup L] [Module R L] {j : M →ₗ[R] L} {P : L →ₗ[R] M}
    {Q : Submodule R L} (hj : Function.LeftInverse P j) (hQ : Q ≤ ker P) :
    Function.Injective (j.coprod Q.subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  rw [coprod_apply, Submodule.subtype_apply] at hx
  have h1 : x.1 = 0 := by
    simpa [hj x.1, mem_ker.1 (hQ x.2.property)] using congrArg P hx
  rw [h1, map_zero, zero_add] at hx
  exact Prod.ext h1 (Subtype.ext hx)

section KerProdMap

variable {R L M N : Type*} [Semiring R] [AddCommMonoid L] [Module R L] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N]

variable (L) in
/-- The kernel of `id × g : L × M → L × N` is the kernel of `g`, embedded in the second factor. -/
def kerEquivKerIdProdMap (g : M →ₗ[R] N) :
    ker g ≃ₗ[R] ker ((LinearMap.id : L →ₗ[R] L).prodMap g) where
  toFun x := ⟨(0, x), by simp⟩
  invFun y := ⟨y.val.2, (Prod.mk_eq_zero.1 (mem_ker.1 y.property)).2⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext (Prod.mk_eq_zero.1 (mem_ker.1 y.property)).1.symm rfl)

@[simp]
theorem coe_kerEquivKerIdProdMap_apply (g : M →ₗ[R] N) (x : ker g) :
    (kerEquivKerIdProdMap L g x : L × M) = (0, (x : M)) := (rfl)

@[simp]
theorem coe_kerEquivKerIdProdMap_symm_apply (g : M →ₗ[R] N)
    (y : ker ((LinearMap.id : L →ₗ[R] L).prodMap g)) :
    ((kerEquivKerIdProdMap L g).symm y : M) = (y : L × M).2 := (rfl)

/-- A vector lies in the kernel of `(id × g) ∘ A` exactly when `A` sends it to `(0, y)` with
`g y = 0`. -/
theorem mem_ker_id_prodMap_comp_iff {P : Type*} [AddCommMonoid P] [Module R P]
    (A : P →ₗ[R] L × M) (g : M →ₗ[R] N) {x : P} :
    x ∈ ker ((LinearMap.id : L →ₗ[R] L).prodMap g ∘ₗ A) ↔ (A x).1 = 0 ∧ g (A x).2 = 0 := by
  simp

/-- If `ker g ≤ ker g'`, then the kernel of `(id × g) ∘ A` lies in that of `(id × g') ∘ A`. -/
theorem ker_id_prodMap_comp_mono {P N' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid N']
    [Module R N'] (A : P →ₗ[R] L × M) {g : M →ₗ[R] N} {g' : M →ₗ[R] N'} (h : ker g ≤ ker g') :
    ker ((LinearMap.id : L →ₗ[R] L).prodMap g ∘ₗ A) ≤
      ker ((LinearMap.id : L →ₗ[R] L).prodMap g' ∘ₗ A) := by
  rw [ker_comp, ker_comp, ker_prodMap, ker_prodMap]
  exact Submodule.comap_mono (Submodule.prod_mono le_rfl h)

/-- A vector of the kernel of `(id × g) ∘ A` on which `f ∘ snd ∘ A` does not vanish lies outside
the kernel of `(id × (f, g)) ∘ A`. -/
theorem notMem_range_inclusion_ker_id_prodMap_comp {P N' : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid N'] [Module R N'] (A : P →ₗ[R] L × M) {f : M →ₗ[R] N} {g : M →ₗ[R] N'}
    {v : ker ((LinearMap.id : L →ₗ[R] L).prodMap g ∘ₗ A)} (hv : f (A v).2 ≠ 0) :
    v ∉ range (Submodule.inclusion
      (ker_id_prodMap_comp_mono A ((ker_prod f g).trans_le inf_le_right))) := by
  rintro ⟨x, rfl⟩
  exact hv (congrArg Prod.fst ((mem_ker_id_prodMap_comp_iff A _).1 x.property).2)

end KerProdMap

end LinearMap

namespace Submodule

variable {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂]

/-- A product of submodules lies in another product exactly when each factor lies in the
corresponding factor. Unlike `Set.prod_subset_prod_iff`, no nonemptiness hypothesis is needed,
because every submodule contains `0`. -/
theorem prod_le_prod_iff {p p' : Submodule R M₁} {q q' : Submodule R M₂} :
    p.prod q ≤ p'.prod q' ↔ p ≤ p' ∧ q ≤ q' :=
  ⟨fun h ↦ ⟨fun x hx ↦ (h (x := (x, 0)) ⟨hx, zero_mem q⟩).1,
    fun y hy ↦ (h (x := (0, y)) ⟨zero_mem p, hy⟩).2⟩, fun h ↦ prod_mono h.1 h.2⟩

/-- Exchanging the factors exchanges the factors of a product submodule. -/
@[simp]
theorem map_prodComm_prod {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N]
    (p : Submodule R M) (q : Submodule R N) :
    (p.prod q).map (LinearEquiv.prodComm R M N).toLinearMap = q.prod p := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.2, hy.1⟩
  · exact fun h ↦ ⟨(x.2, x.1), ⟨h.2, h.1⟩, rfl⟩

/-- Reassociating a triple product reassociates the factors of a product submodule. -/
@[simp]
theorem map_prodAssoc_prod {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (p : Submodule R M) (q : Submodule R N) (s : Submodule R P) :
    ((p.prod q).prod s).map (LinearEquiv.prodAssoc R M N P).toLinearMap = p.prod (q.prod s) := by
  ext ⟨a, b, c⟩
  rw [map_equiv_eq_comap_symm]
  exact and_assoc

end Submodule

namespace Module.Basis

/-- Reassociating `(E × F) × G` as `E × (F × G)` carries the ordered product basis `(b × c) × d`,
indexed by `Fin (m + n + p)`, to the ordered product basis `b × (c × d)`, reindexed along
`m + n + p = m + (n + p)`. -/
theorem map_prodAssoc_prod {R E F G : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F] [AddCommMonoid G] [Module R G] {m n p : ℕ}
    (b : Basis (Fin m) R E) (c : Basis (Fin n) R F) (d : Basis (Fin p) R G) :
    ((((b.prod c).reindex finSumFinEquiv).prod d).reindex finSumFinEquiv).map
        (LinearEquiv.prodAssoc R E F G) =
      ((b.prod ((c.prod d).reindex finSumFinEquiv)).reindex finSumFinEquiv).reindex
        (finCongr (add_assoc m n p).symm) := by
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left k =>
      have h : Fin.cast (add_assoc m n p) (Fin.castAdd p (Fin.castAdd n k)) =
          Fin.castAdd (n + p) k := Fin.ext rfl
      simp [Basis.prod_apply, h]
    | right k =>
      have h : Fin.cast (add_assoc m n p) (Fin.castAdd p (Fin.natAdd m k)) =
          Fin.natAdd m (Fin.castAdd p k) := Fin.ext rfl
      simp [Basis.prod_apply, h]
  | right k =>
    have h : Fin.cast (add_assoc m n p) (Fin.natAdd (m + n) k) =
        Fin.natAdd m (Fin.natAdd n k) := Fin.ext (Nat.add_assoc m n k)
    simp [Basis.prod_apply, h]

end Module.Basis

namespace LinearMap

/-- A linear map on `R × V` splits along the direction `(1, v)`:
`ζ (a, x) = a • ζ (1, v) + ζ (0, x - a • v)`. -/
theorem map_eq_fst_smul_add {R V M F : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [AddCommMonoid M] [Module R M] [FunLike F (R × V) M] [LinearMapClass F R (R × V) M] (ζ : F)
    (v : V) (p : R × V) : ζ p = p.1 • ζ (1, v) + ζ (0, p.2 - p.1 • v) := by
  rw [← map_smul, ← map_add]
  congr 1
  ext <;> simp

section TripleProduct

section CommSemiring

variable {R E F E' F' : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid F]
  [Module R F] [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']

/-- A linear map `E × F × R → E' × F' × R` carrying the hyperplane `z = 0` into `z = 0`
multiplies the `z` coordinate by the `z` coordinate of the image of `(0, 0, 1)`. -/
theorem snd_snd_apply_eq_mul (S : E × F × R →ₗ[R] E' × F' × R)
    (hS : ∀ y : E × F × R, y.2.2 = 0 → (S y).2.2 = 0) (y : E × F × R) :
    (S y).2.2 = (S (0, 0, 1)).2.2 * y.2.2 := by
  have hy : y = (y.1, y.2.1, 0) + y.2.2 • ((0, 0, 1) : E × F × R) := by
    ext <;> simp
  rw [hy, map_add, map_smul, Prod.snd_add, Prod.snd_add, hS _ rfl]
  simp [mul_comm]

end CommSemiring

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]

/-- **A linear map on `R × R × R` in the standard basis.** A linear map `L` out of `R × R × R`
sends `v = (x, y, z)` to `x • L (1, 0, 0) + y • L (0, 1, 0) + z • L (0, 0, 1)`. -/
theorem apply_eq_smul_add_smul_add_smul (L : R × R × R →ₗ[R] E) (v : R × R × R) :
    L v = v.1 • L (1, 0, 0) + v.2.1 • L (0, 1, 0) + v.2.2 • L (0, 0, 1) := by
  have hv : v = v.1 • ((1, 0, 0) : R × R × R) + v.2.1 • ((0, 1, 0) : R × R × R) +
      v.2.2 • ((0, 0, 1) : R × R × R) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]

end TripleProduct

variable {R : Type*} [Ring R] [HasUniqueDiv R]

/-- A linear endomorphism of `R × R × R` that preserves the third coordinate and intertwines the
map `(x, y, z) ↦ (x, -y, 0)` with itself preserves the first two coordinate axes and fixes the
third basis vector. -/
theorem axes_of_commute_neg_snd (A : R × R × R →ₗ[R] R × R × R) (hz : ∀ u, (A u).2.2 = u.2.2)
    (hc : ∀ u : R × R × R, A (u.1, -u.2.1, 0) = ((A u).1, -(A u).2.1, 0)) :
    A (1, 0, 0) = ((A (1, 0, 0)).1, 0, 0) ∧ A (0, 1, 0) = (0, (A (0, 1, 0)).2.1, 0) ∧
      A (0, 0, 1) = (0, 0, 1) := by
  have h₁ : A (1, 0, 0) = ((A (1, 0, 0)).1, 0, 0) := by
    have h := congrArg (fun v : R × R × R => v.2.1) (hc (1, 0, 0))
    simp only [neg_zero] at h
    exact Prod.ext rfl (Prod.ext (self_eq_neg.1 h) (hz (1, 0, 0)))
  have h₂ : A (0, 1, 0) = (0, (A (0, 1, 0)).2.1, 0) := by
    have h := congrArg Prod.fst (hc (0, 1, 0))
    have hneg : A (0, -1, 0) = -A (0, 1, 0) := by
      simpa using A.map_neg (0, 1, 0)
    rw [hneg] at h
    simp only [Prod.fst_neg] at h
    exact Prod.ext (neg_eq_self.1 h) (Prod.ext rfl (hz (0, 1, 0)))
  have h₃ : A (0, 0, 1) = (0, 0, 1) := by
    have h := hc (0, 0, 1)
    simp only [neg_zero] at h
    have hzero : A (0, 0, 0) = 0 := A.map_zero
    rw [hzero] at h
    exact Prod.ext (congrArg Prod.fst h).symm
      (Prod.ext (neg_eq_zero.1 (congrArg (fun v : R × R × R => v.2.1) h).symm) (hz (0, 0, 1)))
  exact ⟨h₁, h₂, h₃⟩

end LinearMap

namespace TauCeti

namespace LinearMap

variable {R S E E' : Type*} [Semiring R] [CommSemiring S] [SMul R S] [AddCommMonoid E]
  [Module R E] [Module S E] [IsScalarTower R S E] [AddCommMonoid E'] [Module R E'] [Module S E']
  [IsScalarTower R S E']

/-- **Multiplication by a scalar on a product of modules is carried out blockwise.** Read as an
`R`-linear map, multiplication by `c : S` on `E × E'` is the `LinearMap.prodMap` of the
multiplications by `c` on the two factors. -/
theorem lsmul_restrictScalars_prodMap (c : S) :
    (LinearMap.lsmul S (E × E') c).restrictScalars R =
      LinearMap.prodMap ((LinearMap.lsmul S E c).restrictScalars R)
        ((LinearMap.lsmul S E' c).restrictScalars R) := by
  ext <;> simp

end LinearMap

end TauCeti

namespace LinearMap

/-- **Eliminating the first coordinate.** Let `A : K × E → C` be onto and injective on `K × W₀`,
`ℓ` a linear form with `ℓ (A (1, 0)) = 1`, and `Q` a surjection whose kernel is the line of
`A (1, 0)`. Then `B v = A (-ℓ (A (0, v)), v)`, the point of the image of `A` over `v` killed by
`ℓ`, composed with `Q` is onto, and its kernel meets `W₀` only in `0`. -/
theorem range_comp_eq_top_and_disjoint_ker {K E C C' : Type*} [Ring K] [AddCommGroup E]
    [Module K E] [AddCommGroup C] [Module K C] [AddCommGroup C'] [Module K C']
    (A : K × E →ₗ[K] C) (hA : Function.Surjective A) {W₀ : Submodule K E}
    (hinj : ∀ v ∈ (⊤ : Submodule K K).prod W₀, A v = 0 → v = 0)
    (ℓ : C →ₗ[K] K) (hℓ : ℓ (A (1, 0)) = 1) (Q : C →ₗ[K] C') (hQ : Function.Surjective Q)
    (hQker : ker Q = K ∙ A (1, 0)) (B : E →ₗ[K] C)
    (hB : ∀ v, B v = A (-ℓ (A (0, v)), v)) :
    range (Q ∘ₗ B) = ⊤ ∧ Disjoint (ker (Q ∘ₗ B)) W₀ := by
  -- `B v = A (D v, v)` with `D v = -ℓ (A (0, v))`, which lies in the kernel of `ℓ`.
  have hAσ (v : E) : B v = (-ℓ (A (0, v))) • A (1, 0) + A (0, v) := by
    rw [hB, ← map_smul, ← map_add]
    simp
  have hℓB (v : E) : ℓ (B v) = 0 := by
    simp [hAσ, hℓ]
  have hQ0 : Q (A (1, 0)) = 0 := by
    rw [← mem_ker, hQker]
    exact Submodule.mem_span_singleton_self _
  refine ⟨range_eq_top.2 fun c' ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hQ c'
    obtain ⟨w, rfl⟩ := hA c
    -- `A w = B w.2 + (w.1 + ℓ (A (0, w.2))) • A (1, 0)`, and `Q` kills `A (1, 0)`.
    have hw : A w = B w.2 + (w.1 + ℓ (A (0, w.2))) • A (1, 0) := by
      rw [hB, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    exact ⟨w.2, by simp [hw, hQ0]⟩
  · rw [Submodule.disjoint_def]
    intro v hv hvW
    -- `Q (B v) = 0` puts `B v` on the line of `A (1, 0)`, and `ℓ (B v) = 0` makes it `0`.
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
      (hQker ▸ mem_ker.2 (mem_ker.1 hv) : B v ∈ K ∙ A (1, 0))
    have ht0 : t = 0 := by simpa [← ht, hℓ] using hℓB v
    have h0 := hinj _ (Submodule.mem_prod.2 ⟨trivial, hvW⟩)
      ((hB v).symm.trans (by simp [← ht, ht0]))
    exact congrArg Prod.snd h0

end LinearMap

namespace LinearMap

variable {𝕜 E N E' N' : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid N] [Module 𝕜 N]
  [AddCommMonoid E'] [Module 𝕜 E'] [AddCommMonoid N'] [Module 𝕜 N']

/-- The normal blocks of left-inverse product maps are left inverses when the
left inverse sends the first factor into the first factor.

Adapted from
`HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/HolomorphicNormalTransition.lean`
in `Paul-Lez/HodgeConjecture`, commit `2ead713179628a3c738197d5996f51c8a9c886ac`. -/
theorem snd_apply_inr_leftInverse {A : (E × N) →ₗ[𝕜] (E' × N')}
    {B : (E' × N') →ₗ[𝕜] (E × N)}
    (hBA : B.comp A = LinearMap.id)
    (hBT : ∀ v : E', (B (v, 0)).2 = 0) :
    Function.LeftInverse (fun v : N' ↦ (B (0, v)).2) (fun v : N ↦ (A (0, v)).2) := by
  intro v
  have h : (B (A (0, v))).2 = v := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      congrArg Prod.snd (DFunLike.congr_fun hBA (0, v))
  have hs : A (0, v) = ((A (0, v)).1, 0) + (0, (A (0, v)).2) := by simp
  rw [hs, map_add, Prod.snd_add, hBT, zero_add] at h
  exact h

end LinearMap
