/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
import TauCeti.Algebra.BigOperators.Group.List

/-!
# Gradings of morphisms and homotopies of type `DA` bimodules

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by nonabelian groups with
distinguished central elements, and type `DA` bimodules `^B P_A` by sets `U` with a left action of
the grading group `G_B` of `B` and a right action of the grading group `G_A` of `A`, written as a
left action of `G_Aᵐᵒᵖ`, `u · g = op g • u`
(`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic`).
This file grades the homomorphisms and homotopies of type `DA` bimodules of
`TauCeti.LowDimTopology.Bordered.TypeDA.Hom` and shows that the constructions on them respect the
gradings: identities, sums, composites, mapping cones and the morphisms they induce on box tensor
products with a graded type `D` structure. It is the bimodule counterpart of the gradings of
morphisms and homotopies of type `A` modules in
`TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic`.

As there, `l` is the degree of the differentials (`λ⁻¹` in the bordered algebras), and the
bimodules `P` and `P'` are graded by `gr : Y → U` and `gr' : Y' → U` over the same biset `U`.

* **Homogeneous homomorphisms and homotopies.** A homomorphism `f : P → P'` is homogeneous of
  degree `c` (`TauCeti.TypeDAHom.IsHomogeneous`) when its coefficients form a homogeneous family of
  degree `c` (`TauCeti.IsHomogeneousFamily`): `f¹_{n+1}` has degree `c λ^n = c l^{-n}`, so `f¹₁` is
  a morphism of type `D` structures of degree `c`. A homotopy between homomorphisms of degree `c`
  is homogeneous (`TauCeti.TypeDAHom.Homotopy.IsHomogeneous`) when `h¹_{n+1}` has degree
  `l⁻¹ c l^{-n}`, the degree that the relation `∂h = f + g` requires, since `∂` raises degrees by
  `l`.
* **Identities, sums and composites.** The identity of a bimodule is homogeneous of degree `1`
  when the idempotents of `B` have degree `1` (`TauCeti.TypeDAHom.isHomogeneous_id`), sums of
  homomorphisms of degree `c` have degree `c`, and the composite of homomorphisms of degrees `c`
  and `c'` has degree `c c'` (`TauCeti.TypeDAHom.IsHomogeneous.comp`) for central `l` and `c'` when
  the two actions on `U` commute: the term `fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ)` has degree
  `c l^{-i} c' l^{-j} = c c' l^{-n}`. The zero homotopy is homogeneous, and homogeneous homotopies
  can be reversed and concatenated.
* **Mapping cones.** For central `c`, the mapping cone of `f` (`TauCeti.TypeDAHom.cone`) is graded
  by `gr` on `Y` and the shifted grading `l c⁻¹ • gr'` on `Y'` exactly when `P` and `P'` are graded
  and `f` is homogeneous of degree `c` (`TauCeti.TypeDAHom.isGraded_cone_iff`): the shift turns the
  degree `c l^{-n}` of the corner block into the degree `l^{1-n}` of the operations.
* **Box tensor products.** Let `N` be a type `D` structure over `A` whose structure map has central
  degree `l_A`, and let `π : U → T → V` be a map into a left `G_B`-set that grades the box tensor
  products `P ⊠ N` and `P' ⊠ N` as in
  `TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices`. Then `f ⊠ N` has degree `c`
  (`TauCeti.TypeDAHom.IsHomogeneous.boxMorphism_mem_homogeneousMatrices`) and `H ⊠ N` has degree
  `l⁻¹ c`
  (`TauCeti.TypeDAHom.Homotopy.IsHomogeneous.boxMorphism_mem_homogeneousMatrices`), and likewise for
  their restrictions `f ⊠_I N` and `H ⊠_I N` to the box tensor products over the idempotents. So
  the homotopy equivalence of box tensor products induced by a homotopy equivalence of type `DA`
  bimodules by homomorphisms of degree `1` and homotopies of degree `l⁻¹`
  (`TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence`) has maps of degree `1` and homotopies of
  degree `l⁻¹`. Only the coefficients of `f` and `H`
  enter `f ⊠ N` and `H ⊠ N`, so these statements need no grading of the bimodules themselves, and
  no boundedness, since an infinite sum is `0` by the convention of `TauCeti.boxMatrix`.

## Main definitions

* `TauCeti.TypeDAHom.IsHomogeneous`: a homomorphism of graded type `DA` bimodules homogeneous of
  degree `c`.
* `TauCeti.TypeDAHom.Homotopy.IsHomogeneous`: a homotopy with `h¹_{n+1}` of degree `l⁻¹ c l^{-n}`.

## Main results

* `TauCeti.TypeDAHom.isHomogeneous_id`, `TauCeti.TypeDAHom.IsHomogeneous.add` and
  `TauCeti.TypeDAHom.IsHomogeneous.comp`: identities, sums and composites of homogeneous
  homomorphisms.
* `TauCeti.TypeDAHom.Homotopy.isHomogeneous_refl`, `TauCeti.TypeDAHom.Homotopy.IsHomogeneous.symm`
  and `TauCeti.TypeDAHom.Homotopy.IsHomogeneous.trans`: homogeneous homotopies form an equivalence
  relation.
* `TauCeti.TypeDAHom.isGraded_cone_iff`: the mapping cone is graded exactly when the bimodules are
  graded and the homomorphism is homogeneous.
* `TauCeti.TypeDAHom.IsHomogeneous.boxMorphism_mem_homogeneousMatrices` and
  `TauCeti.TypeDAHom.Homotopy.IsHomogeneous.boxMorphism_mem_homogeneousMatrices`: the degrees of
  `f ⊠ N` and `H ⊠ N`, with their restrictions over the idempotents
  `TauCeti.TypeDAHom.IsHomogeneous.boxTensorMorphism_mem_homogeneousMatrices` and
  `TauCeti.TypeDAHom.Homotopy.IsHomogeneous.boxTensorMorphism_mem_homogeneousMatrices`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (morphisms and homotopies of type `DA` bimodules, and gradings of bimodules by sets with
  commuting left and right actions).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element and of box tensor products).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B}
  {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y'']
  {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {P'' : TypeDAStructure dA dB ιB Y''} {gr : Y → U} {gr' : Y' → U} {gr'' : Y'' → U}

namespace TypeDAHom

/-! ### Homogeneous homomorphisms -/

/-- A homomorphism `f : P → P'` of type `DA` bimodules graded by `gr` and `gr'`, with differentials
of degree `l` (`λ⁻¹` in the bordered algebras), is **homogeneous of degree `c`** when its
coefficients form a homogeneous family of degree `c` (`TauCeti.IsHomogeneousFamily`): `f¹_{n+1}`
has degree `c λ^n = c l^{-n}`, so for inputs `aᵢ` of degrees `gᵢ` the matrix `fₙ(a₁, …, aₙ)` from
`y` to `y'` is a sum of elements of the degrees `h` with
`h • gr' y' = c l^{-n} • gr y · (g₁ ⋯ gₙ)`. In particular `f¹₁` is a morphism of type `D`
structures of degree `c`. A grading-preserving homomorphism of graded bimodules is one homogeneous
of degree `1`. -/
def IsHomogeneous (f : TypeDAHom P P') (Ag : GA → Submodule R A) (Bg : GB → Submodule R B)
    (gr : Y → U) (gr' : Y' → U) (l c : GB) : Prop :=
  IsHomogeneousFamily f.coeff Ag Bg gr gr' l c

variable {f g : TypeDAHom P P'} {l c : GB}

/-- The definition of a homogeneous homomorphism, unfolded. -/
theorem isHomogeneous_iff :
    f.IsHomogeneous Ag Bg gr gr' l c ↔ IsHomogeneousFamily f.coeff Ag Bg gr gr' l c :=
  Iff.rfl

namespace IsHomogeneous

/-- The matrix `fₙ(a₁, …, aₙ)` of a homomorphism homogeneous of degree `c` has degree
`c l^{-n}`. -/
theorem coeff_mem (hf : f.IsHomogeneous Ag Bg gr gr' l c) {n : ℕ} {g : Fin n → GA}
    {a : Fin n → A} (ha : ∀ i, a i ∈ Ag (g i)) :
    f.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr'
      (c * l ^ (-(n : ℤ))) :=
  IsHomogeneousFamily.coeff_mem hf ha

/-- The component `f¹₁` of a homomorphism homogeneous of degree `c` is a morphism of type `D`
structures of degree `c`. -/
theorem coeff_zero_mem (hf : f.IsHomogeneous Ag Bg gr gr' l c) (a : Fin 0 → A) :
    f.coeff 0 a ∈ homogeneousMatrices Bg gr gr' c :=
  IsHomogeneousFamily.coeff_zero_mem hf a

/-- The sum of two homomorphisms homogeneous of degree `c` is homogeneous of degree `c`. -/
theorem add (hf : f.IsHomogeneous Ag Bg gr gr' l c) (hg : g.IsHomogeneous Ag Bg gr gr' l c) :
    (f + g).IsHomogeneous Ag Bg gr gr' l c := by
  rw [isHomogeneous_iff, show (f + g).coeff = fun n ↦ f.coeff n + g.coeff n from
    funext (add_coeff f g)]
  exact IsHomogeneousFamily.add hf hg

end IsHomogeneous

/-- The zero homomorphism is homogeneous of every degree. -/
theorem isHomogeneous_zero : (0 : TypeDAHom P P').IsHomogeneous Ag Bg gr gr' l c := by
  rw [isHomogeneous_iff, show (0 : TypeDAHom P P').coeff = fun _ ↦ 0 from funext zero_coeff]
  exact isHomogeneousFamily_zero

/-- **The identity is homogeneous of degree `1`.** Over a ring of characteristic two, when the
idempotents `ιB s` have degree `1`, the identity homomorphism of a type `DA` bimodule, with
`f¹₁(y) = ιB (idem y) ⊗ y` and no higher terms, is homogeneous of degree `1` for any grading of
its generators and any degree `l` of the differentials. -/
theorem isHomogeneous_id [DecidableEq Y] [CharP R 2] (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (hι1 : ∀ s, ιB s ∈ Bg 1) (l : GB) :
    (id P hι hdι).IsHomogeneous Ag Bg gr gr l 1 := by
  rw [isHomogeneous_iff, isHomogeneousFamily_iff]
  intro n g a _
  rcases eq_or_ne n 0 with rfl | hn
  · refine mem_homogeneousMatrices_iff.mpr fun y y' ↦ ?_
    simp only [id_coeff_apply, ↓reduceIte]
    rcases eq_or_ne y y' with rfl | hy
    · rw [Matrix.diagonal_apply_eq]
      exact Submodule.mem_iSup_of_mem ⟨1, by simp⟩ (hι1 _)
    · rw [Matrix.diagonal_apply_ne _ hy]
      exact zero_mem _
  · rw [id_coeff_eq_zero P hι hdι hn]
    exact zero_mem _

/-- **Composites of homogeneous homomorphisms.** Over a ring of characteristic two, when the
grading of `B` is multiplicative, the two actions on `U` commute, and `l` and `c'` are central,
the composite of homomorphisms homogeneous of degrees `c` and `c'` is homogeneous of degree
`c c'`: the term `fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ)` of `(g ∘ f)ₙ(a₁, …, aₙ)` has degree
`c l^{-i} c' l^{-j} = c c' l^{-n}`. -/
theorem IsHomogeneous.comp [CharP R 2] [SMulCommClass GB GAᵐᵒᵖ U]
    (hB : ∀ {g h : GB} {a b : B}, a ∈ Bg g → b ∈ Bg h → a * b ∈ Bg (g * h))
    (hdB : IsUngradedDGAlgebra dB) {f : TypeDAHom P P'} {f' : TypeDAHom P' P''} {c : GB}
    {l c' : Subgroup.center GB} (hf : f.IsHomogeneous Ag Bg gr gr' l c)
    (hf' : f'.IsHomogeneous Ag Bg gr' gr'' l c') :
    (f'.comp f hdB).IsHomogeneous Ag Bg gr gr'' l (c * c') := by
  rw [isHomogeneous_iff, isHomogeneousFamily_iff]
  intro n g a ha
  rw [comp_coeff_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  set g₁ : Fin k → GA := fun i ↦ g ⟨i, by omega⟩
  set g₂ : Fin (n - k) → GA := fun i ↦ g ⟨k + i, by omega⟩
  -- Translate the first factor by the degree of the inputs of the second, so that the column
  -- grading of the first factor is the row grading of the second.
  have h₁ := mem_homogeneousMatrices_comp (φ := fun u ↦ op (List.ofFn g₂).prod • u)
    (fun h u ↦ (smul_comm h _ u).symm) (hf.coeff_mem (g := g₁) fun i ↦ ha _)
  have h₂ := hf'.coeff_mem (g := g₂) fun i ↦ ha _
  have h := mul_mem_homogeneousMatrices hB
    (Subgroup.mul_mem _ c'.property (Subgroup.zpow_mem _ l.property _)) h₁ h₂
  -- The degrees `c l^{-k}` and `c' l^{-(n-k)}` multiply to `c c' l^{-n}`, as `c'` is central.
  have hdeg : c * (l : GB) ^ (-(k : ℤ)) * ((c' : GB) * (l : GB) ^ (-((n - k : ℕ) : ℤ))) =
      c * c' * (l : GB) ^ (-(n : ℤ)) := by
    have hc' : Commute ((l : GB) ^ (-(k : ℤ))) c' :=
      Subgroup.mem_center_iff.mp c'.property _
    rw [hc'.mul_mul_mul_comm, ← zpow_add]
    congr 2
    omega
  rw [hdeg] at h
  convert h using 2
  ext y
  rw [Function.comp_apply, smul_smul, ← op_mul, List.prod_ofFn_mul_prod_ofFn hk g]

/-! ### Mapping cones -/

/-- **The grading of a mapping cone.** Let the two actions on `U` commute, and let `c` be central.
The mapping cone of a homomorphism `f : P → P'` (`TauCeti.TypeDAHom.cone`) is graded by `gr` on
`Y` and the shifted grading `l c⁻¹ • gr'` on `Y'` exactly when `P` is graded by `gr`, `P'` by
`gr'`, and `f` is homogeneous of degree `c`: the shift by the central element `l c⁻¹` leaves the
degrees of the operations of `P'` unchanged and turns the degree `c l^{-n}` of the corner block
into the degree `l^{1-n}` of the operations. -/
theorem isGraded_cone_iff [SMulCommClass GB GAᵐᵒᵖ U] {f : TypeDAHom P P'}
    {l c : Subgroup.center GB} :
    f.cone.IsGraded Ag Bg (Sum.elim gr fun y' ↦ ((l : GB) * (c : GB)⁻¹) • gr' y') l ↔
      P.IsGraded Ag Bg gr l ∧ P'.IsGraded Ag Bg gr' l ∧ f.IsHomogeneous Ag Bg gr gr' l c := by
  have hk : (l : GB) * (c : GB)⁻¹ ∈ Subgroup.center GB :=
    Subgroup.mul_mem _ l.property (Subgroup.inv_mem _ c.property)
  -- On each length, the condition on the cone splits into its four blocks.
  have hblock (n : ℕ) (g : Fin n → GA) (a : Fin n → A) :
      f.cone.coeff n a ∈ homogeneousMatrices Bg
          (fun i ↦ op (List.ofFn g).prod •
            Sum.elim gr (fun y' ↦ ((l : GB) * (c : GB)⁻¹) • gr' y') i)
          (Sum.elim gr fun y' ↦ ((l : GB) * (c : GB)⁻¹) • gr' y')
          ((l : GB) ^ (1 - (n : ℤ))) ↔
        P.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr
            ((l : GB) ^ (1 - (n : ℤ))) ∧
          P'.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr' y) gr'
            ((l : GB) ^ (1 - (n : ℤ))) ∧
          f.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr'
            ((c : GB) * (l : GB) ^ (-(n : ℤ))) := by
    have hrow : (fun i ↦ op (List.ofFn g).prod •
        Sum.elim gr (fun y' ↦ ((l : GB) * (c : GB)⁻¹) • gr' y') i) =
        Sum.elim (fun y ↦ op (List.ofFn g).prod • gr y)
          (fun y' ↦ ((l : GB) * (c : GB)⁻¹) • op (List.ofFn g).prod • gr' y') := by
      funext i
      rcases i with y | y'
      · rfl
      · exact (smul_comm _ _ _).symm
    have hdeg : (l : GB) ^ (1 - (n : ℤ)) =
        (l : GB) * (c : GB)⁻¹ * ((c : GB) * (l : GB) ^ (-(n : ℤ))) := by
      rw [mul_assoc, inv_mul_cancel_left, sub_eq_add_neg, zpow_add, zpow_one]
    rw [cone_coeff_apply, hrow, fromBlocks_mem_homogeneousMatrices_iff,
      -- The block of `P'`: the central shift of both gradings leaves its degree unchanged.
      mem_homogeneousMatrices_smul_smul_iff hk,
      -- The corner block `f`: the shift of its columns turns the degree `c l^{-n}` into
      -- `l c⁻¹ c l^{-n} = l^{1-n}`.
      ← mem_homogeneousMatrices_smul_right_iff hk (c := (c : GB) * (l : GB) ^ (-(n : ℤ))),
      ← hdeg]
    simp only [zero_mem, true_and]
    tauto
  simp only [TypeDAStructure.isGraded_iff, isHomogeneous_iff, isHomogeneousFamily_iff, hblock,
    forall_and]

/-! ### Homogeneous homotopies -/

namespace Homotopy

/-- A homotopy `H` between homomorphisms `f` and `g` of graded type `DA` bimodules homogeneous of
degree `c` is **homogeneous** when its coefficients form a homogeneous family of degree `l⁻¹ c`
(`TauCeti.IsHomogeneousFamily`): `h¹_{n+1}` has degree `l⁻¹ c l^{-n}`, one `l` below the components
of `f` and `g`. This is the degree that the homotopy relation `∂h = f + g` requires, since the
differential of morphisms raises degrees by `l`. -/
def IsHomogeneous (H : f.Homotopy g) (Ag : GA → Submodule R A) (Bg : GB → Submodule R B)
    (gr : Y → U) (gr' : Y' → U) (l c : GB) : Prop :=
  IsHomogeneousFamily H.coeff Ag Bg gr gr' l (l⁻¹ * c)

variable {H : f.Homotopy g}

/-- The definition of a homogeneous homotopy, unfolded. -/
theorem isHomogeneous_iff :
    H.IsHomogeneous Ag Bg gr gr' l c ↔ IsHomogeneousFamily H.coeff Ag Bg gr gr' l (l⁻¹ * c) :=
  Iff.rfl

/-- The matrix `hₙ(a₁, …, aₙ)` of a homogeneous homotopy between homomorphisms of degree `c` has
degree `l⁻¹ c l^{-n}`. -/
theorem IsHomogeneous.coeff_mem (hH : H.IsHomogeneous Ag Bg gr gr' l c) {n : ℕ}
    {g : Fin n → GA} {a : Fin n → A} (ha : ∀ i, a i ∈ Ag (g i)) :
    H.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr'
      (l⁻¹ * c * l ^ (-(n : ℤ))) :=
  IsHomogeneousFamily.coeff_mem hH ha

/-- The component `h¹₁` of a homogeneous homotopy between homomorphisms of degree `c` is a morphism
of type `D` structures of degree `l⁻¹ c`. -/
theorem IsHomogeneous.coeff_zero_mem (hH : H.IsHomogeneous Ag Bg gr gr' l c) (a : Fin 0 → A) :
    H.coeff 0 a ∈ homogeneousMatrices Bg gr gr' (l⁻¹ * c) :=
  IsHomogeneousFamily.coeff_zero_mem hH a

/-- The zero homotopy from a homomorphism to itself is homogeneous of every degree. -/
theorem isHomogeneous_refl [CharP R 2] (f : TypeDAHom P P') (l c : GB) :
    (refl f).IsHomogeneous Ag Bg gr gr' l c := by
  rw [isHomogeneous_iff, show (refl f).coeff = fun _ ↦ 0 from funext (refl_coeff f)]
  exact isHomogeneousFamily_zero

/-- Reversing a homotopy does not change whether it is homogeneous. -/
@[simp]
theorem isHomogeneous_symm :
    H.symm.IsHomogeneous Ag Bg gr gr' l c ↔ H.IsHomogeneous Ag Bg gr gr' l c := by
  rw [isHomogeneous_iff, isHomogeneous_iff, symm_coeff]

/-- The reverse of a homogeneous homotopy is homogeneous. -/
theorem IsHomogeneous.symm (hH : H.IsHomogeneous Ag Bg gr gr' l c) :
    H.symm.IsHomogeneous Ag Bg gr gr' l c :=
  isHomogeneous_symm.2 hH

/-- Moving a homotopy along equalities of its endpoints does not change whether it is
homogeneous. -/
@[simp]
theorem isHomogeneous_cast {f' g' : TypeDAHom P P'} (hf : f = f') (hg : g = g') :
    (H.cast hf hg).IsHomogeneous Ag Bg gr gr' l c ↔ H.IsHomogeneous Ag Bg gr gr' l c := by
  rw [isHomogeneous_iff, isHomogeneous_iff, cast_coeff]

/-- The concatenation of two homogeneous homotopies of the same degree is homogeneous. -/
theorem IsHomogeneous.trans [CharP R 2] {k : TypeDAHom P P'} {H' : g.Homotopy k}
    (hH : H.IsHomogeneous Ag Bg gr gr' l c) (hH' : H'.IsHomogeneous Ag Bg gr gr' l c) :
    (H.trans H').IsHomogeneous Ag Bg gr gr' l c := by
  rw [isHomogeneous_iff, show (H.trans H').coeff = fun n ↦ H.coeff n + H'.coeff n from
    funext (trans_coeff H H')]
  exact IsHomogeneousFamily.add hH hH'

end Homotopy

/-! ### Box tensor products with a type `D` structure -/

section Box

variable {K : Type*} {ιA : K → A} {X : Type*} [Fintype X] [DecidableEq X] {T : Type*}
  [MulAction GA T] {V : Type*} [MulAction GB V] {N : TypeDStructure dA ιA X}
  {lA : Subgroup.center GA} {grN : X → T} {π : U → T → V}

/-- **The morphism `f ⊠ N` induced by a homogeneous homomorphism is homogeneous.** Let `f` be
homogeneous of degree `c`, and `N` a type `D` structure over `A` whose structure map has central
degree `l_A` for the grading `grN : X → T` by a left `G_A`-set. Let `π : U → T → V` into a left
`G_B`-set be balanced, `π (u · g) t = π u (g • t)`, `G_B`-equivariant, and identify `l_A` with `l`,
`π u (l_A • t) = l • π u t`. Then `f ⊠ N` from `P ⊠ N` to `P' ⊠ N` is a morphism of degree `c` for
the gradings `(y, x) ↦ π (gr y) (grN x)` and `(y', x) ↦ π (gr' y') (grN x)`. -/
theorem IsHomogeneous.boxMorphism_mem_homogeneousMatrices
    (hf : f.IsHomogeneous Ag Bg gr gr' l c) (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hπA : ∀ (g : GA) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u ((lA : GA) • t) = l • π u t) :
    f.boxMorphism N ∈ homogeneousMatrices Bg (fun p ↦ π (gr p.1) (grN p.2))
      (fun p ↦ π (gr' p.1) (grN p.2)) c := by
  rw [boxMorphism_eq_boxMatrix]
  exact IsHomogeneousFamily.boxMatrix_mem_homogeneousMatrices hf hN hπA hπB hπl

/-- **The homotopy `H ⊠ N` induced by a homogeneous homotopy is homogeneous.** Under the hypotheses
of `TauCeti.TypeDAHom.IsHomogeneous.boxMorphism_mem_homogeneousMatrices`, if `H` is a homogeneous
homotopy between homomorphisms of degree `c`, then `H ⊠ N` has degree `l⁻¹ c`, one `l` below
`f ⊠ N` and `g ⊠ N`, as the relation `∂(H ⊠ N) = f ⊠ N + g ⊠ N`
(`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_add`) requires. -/
theorem Homotopy.IsHomogeneous.boxMorphism_mem_homogeneousMatrices {H : f.Homotopy g}
    (hH : H.IsHomogeneous Ag Bg gr gr' l c) (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hπA : ∀ (g : GA) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u ((lA : GA) • t) = l • π u t) :
    H.boxMorphism N ∈ homogeneousMatrices Bg (fun p ↦ π (gr p.1) (grN p.2))
      (fun p ↦ π (gr' p.1) (grN p.2)) (l⁻¹ * c) := by
  rw [Homotopy.boxMorphism_eq_boxMatrix]
  exact IsHomogeneousFamily.boxMatrix_mem_homogeneousMatrices hH hN hπA hπB hπl

variable {idemA : Y → K} {idemA' : Y' → K}

/-- **Over the idempotents**, the morphism `f ⊠_I N` from `P ⊠_I N` to `P' ⊠_I N` induced by a
homomorphism homogeneous of degree `c` has degree `c`, under the hypotheses of
`TauCeti.TypeDAHom.IsHomogeneous.boxMorphism_mem_homogeneousMatrices`. -/
theorem IsHomogeneous.boxTensorMorphism_mem_homogeneousMatrices
    (hf : f.IsHomogeneous Ag Bg gr gr' l c) (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hπA : ∀ (g : GA) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u ((lA : GA) • t) = l • π u t) :
    f.boxTensorMorphism N idemA idemA' ∈ homogeneousMatrices Bg
      (fun p : {p : Y × X // idemA p.1 = N.idem p.2} ↦ π (gr p.val.1) (grN p.val.2))
      (fun q : {q : Y' × X // idemA' q.1 = N.idem q.2} ↦ π (gr' q.val.1) (grN q.val.2)) c := by
  rw [boxTensorMorphism_eq_submatrix]
  exact submatrix_mem_homogeneousMatrices
    (hf.boxMorphism_mem_homogeneousMatrices hN hπA hπB hπl) _ _

/-- **Over the idempotents**, the homotopy `H ⊠_I N` induced by a homogeneous homotopy between
homomorphisms of degree `c` has degree `l⁻¹ c`, under the hypotheses of
`TauCeti.TypeDAHom.IsHomogeneous.boxMorphism_mem_homogeneousMatrices`. -/
theorem Homotopy.IsHomogeneous.boxTensorMorphism_mem_homogeneousMatrices {H : f.Homotopy g}
    (hH : H.IsHomogeneous Ag Bg gr gr' l c) (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hπA : ∀ (g : GA) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u ((lA : GA) • t) = l • π u t) :
    H.boxTensorMorphism N idemA idemA' ∈ homogeneousMatrices Bg
      (fun p : {p : Y × X // idemA p.1 = N.idem p.2} ↦ π (gr p.val.1) (grN p.val.2))
      (fun q : {q : Y' × X // idemA' q.1 = N.idem q.2} ↦ π (gr' q.val.1) (grN q.val.2))
      (l⁻¹ * c) := by
  rw [Homotopy.boxTensorMorphism_eq_submatrix]
  exact submatrix_mem_homogeneousMatrices
    (hH.boxMorphism_mem_homogeneousMatrices hN hπA hπB hπl) _ _

end Box

end TypeDAHom

end TauCeti
