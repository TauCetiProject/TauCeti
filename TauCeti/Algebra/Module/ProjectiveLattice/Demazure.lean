/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Lattices with a Demazure filtration of the quotient

Let `B` be a commutative ring with an ideal `I`, let `K` be a `B`-algebra and `Λ₀` a finite
projective lattice in a `K`-module `V` (`TauCeti.ProjectiveLattice`). This file studies the lattices
`Λ ⊆ Λ₀` equipped with a Demazure filtration of type `μ` of `Λ₀ ⧸ Λ` for the ideal `I`
(`TauCeti.ProjectiveLattice.DemazureSublattice`). For `B = W(R)`, `I = (p)` and `Λ₀ = W(R)ⁿ` these
are the points of the Demazure resolution of the bounded piece `Gr_{≤μ}` of the Witt vector affine
Grassmannian of `GL_n`.

The preimages in `Λ₀` of the steps of the filtration form a chain of `B`-submodules

`Λ₀ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ Λ`, with `I • L i ⊆ L (i + 1)`,

which equals `Λ` from the index `max μ` on (`TauCeti.ProjectiveLattice.DemazureSublattice.step`).
The quotients `L i ⧸ L (i + 1)` are the graded pieces of the filtration. The chain determines the
lattice and the filtration (`TauCeti.ProjectiveLattice.DemazureSublattice.ext`), and every chain of
this shape whose graded pieces are finite projective over `B ⧸ I` of ranks `#{j | i < μ j}` occurs
(`TauCeti.ProjectiveLattice.DemazureSublattice.ofSteps`). All the submodules `L i` lie in the fixed
module `V`, whereas the filtrations of `Λ₀ ⧸ Λ` for different `Λ` live on different modules, so
equalities are best checked on the chain.

For lattices in `B[1/n]^ι` and `I = (n)`, a ring map `f : B → B'` induces a base change
(`TauCeti.ProjectiveLattice.DemazureSublattice.awayNatCastBaseChange`), which replaces each `L i` by
the `B'`-span of its image, and is functorial in `f`. Flatness of `f` is not needed.

## Main definitions

* `TauCeti.ProjectiveLattice.DemazureSublattice I μ Λ₀`: lattices `Λ ⊆ Λ₀` with a Demazure
  filtration of type `μ` of `Λ₀ ⧸ Λ`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.step`: the chain of submodules `L i`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.stepQuotientEquiv`: `L i ⧸ L (i + 1)` is the `i`-th
  graded piece.
* `TauCeti.ProjectiveLattice.DemazureSublattice.ofSteps`: the point defined by a chain.
* `TauCeti.ProjectiveLattice.DemazureSublattice.awayNatCastBaseChange`: base change.

## Main results

* `TauCeti.ProjectiveLattice.DemazureSublattice.ext`: the chain determines the point.
* `TauCeti.ProjectiveLattice.DemazureSublattice.pow_smul_sup_le_step`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.step_eq_pow_smul_sup_iff`: the submodule `L i`
  contains `I ^ i Λ₀ + Λ`, with equality exactly when the `i`-th step of the filtration is the
  `I`-adic one.
* `TauCeti.ProjectiveLattice.DemazureSublattice.step_awayNatCastBaseChange`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.awayNatCastBaseChange_id`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.awayNatCastBaseChange_comp`: the chain of a base
  change, and functoriality.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1, for the description by chains of lattices.
-/

public section

open Finset Module TensorProduct

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {ι : Type*} [Fintype ι]

/-- **Lattices with a Demazure filtration of the quotient.** For an ideal `I` of `B`, a type
`μ : ι → ℕ` and a finite projective lattice `Λ₀` in `V`, a lattice `Λ ⊆ Λ₀` together with a Demazure
filtration of type `μ` of `Λ₀ ⧸ Λ` for the ideal `I`. -/
structure DemazureSublattice (I : Ideal B) (μ : ι → ℕ) (Λ₀ : ProjectiveLattice B K V) where
  /-- The lattice `Λ`. -/
  lattice : ProjectiveLattice B K V
  /-- The lattice `Λ` is contained in `Λ₀`. -/
  lattice_le : lattice ≤ Λ₀
  /-- The Demazure filtration of `Λ₀ ⧸ Λ`. -/
  filtration : I.DemazureFiltration μ (RelQuotient Λ₀ lattice)

namespace DemazureSublattice

variable {I : Ideal B} {μ : ι → ℕ} {Λ₀ : ProjectiveLattice B K V}

section Subquotient

variable {Λ : ProjectiveLattice B K V} (N N' : Submodule B (RelQuotient Λ₀ Λ))

/-- A subquotient of `Λ₀ ⧸ Λ` is the subquotient of `V` cut out by the preimages in `Λ₀`. -/
private noncomputable def subquotientEquiv :
    (↥((N.comap (Submodule.mkQ _)).map Λ₀.toSubmodule.subtype) ⧸
      ((N'.comap (Submodule.mkQ _)).map Λ₀.toSubmodule.subtype).comap
        ((N.comap (Submodule.mkQ _)).map Λ₀.toSubmodule.subtype).subtype) ≃ₗ[B]
      ↥N ⧸ N'.comap N.subtype :=
  (Λ₀.toSubmodule.subtype.mapSubquotientEquivOfInjective (Submodule.injective_subtype _) _ _).trans
    ((Submodule.mkQ _).comapSubquotientEquivOfSurjective (Submodule.mkQ_surjective _) _ _)

private theorem subquotientEquiv_mk (w : N.comap (Submodule.mkQ _)) :
    subquotientEquiv N N' (Submodule.Quotient.mk ⟨w, Submodule.mem_map_of_mem w.property⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk w, w.property⟩ :=
  (congrArg _ (LinearMap.mapSubquotientEquivOfInjective_apply _ _ _ _ w)).trans
    (LinearMap.comapSubquotientEquivOfSurjective_apply _ _ _ _ w)

/-- A submodule `P` with `Λ ⊆ P ⊆ Λ₀` is the preimage in `Λ₀` of its image in `Λ₀ ⧸ Λ`. -/
private theorem map_comap_mkQ_map_comap {P : Submodule B V} (h : Λ.toSubmodule ≤ P)
    (h' : P ≤ Λ₀.toSubmodule) :
    (((P.comap Λ₀.toSubmodule.subtype).map
      (Submodule.mkQ (Λ.toSubmodule.comap Λ₀.toSubmodule.subtype))).comap (Submodule.mkQ _)).map
        Λ₀.toSubmodule.subtype = P := by
  rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono h),
    Submodule.map_comap_subtype, inf_eq_right.mpr h']

end Subquotient

section Step

variable (x : DemazureSublattice I μ Λ₀)

/-- **The chain of a lattice with a Demazure filtration.** The submodule `L i` of `V` is the
preimage in `Λ₀` of the `i`-th step of the filtration of `Λ₀ ⧸ Λ`. -/
def step (i : ℕ) : Submodule B V :=
  ((x.filtration.N i).comap (Submodule.mkQ _)).map Λ₀.toSubmodule.subtype

variable {x} in
/-- A vector lies in `L i` exactly when it lies in `Λ₀` and its class lies in the `i`-th step of the
filtration of `Λ₀ ⧸ Λ`. -/
theorem mem_step_iff {i : ℕ} {v : V} :
    v ∈ x.step i ↔
      ∃ h : v ∈ Λ₀, (Submodule.Quotient.mk ⟨v, h⟩ : RelQuotient Λ₀ x.lattice) ∈
        x.filtration.N i := by
  simp [step]

/-- The `i`-th step of the filtration is the image of `L i` in `Λ₀ ⧸ Λ`. -/
theorem filtration_N_eq_map (i : ℕ) : x.filtration.N i =
    ((x.step i).comap Λ₀.toSubmodule.subtype).map (Submodule.mkQ _) := by
  rw [step, Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]

/-- The chain starts at `Λ₀`. -/
@[simp]
theorem step_zero : x.step 0 = Λ₀.toSubmodule := by
  simp [step]

/-- The chain is decreasing. -/
theorem step_antitone : Antitone x.step := fun _ _ h ↦
  Submodule.map_mono (Submodule.comap_mono (x.filtration.antitone h))

/-- The chain lies in `Λ₀`. -/
theorem step_le (i : ℕ) : x.step i ≤ Λ₀.toSubmodule :=
  Submodule.map_subtype_le _ _

/-- The ideal `I` carries each member of the chain into the next. -/
theorem smul_step_le (i : ℕ) : I • x.step i ≤ x.step (i + 1) := by
  rw [step, ← Submodule.map_smul'']
  refine Submodule.map_mono (Submodule.map_le_iff_le_comap.mp ?_)
  rw [Submodule.map_smul'', Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
  exact x.filtration.smul_le i

private theorem map_comap_pow_smul_top (i : ℕ) :
    ((I ^ i • ⊤ : Submodule B (RelQuotient Λ₀ x.lattice)).comap (Submodule.mkQ _)).map
      Λ₀.toSubmodule.subtype = I ^ i • Λ₀.toSubmodule ⊔ x.lattice.toSubmodule := by
  rw [← Submodule.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'',
    Submodule.comap_map_mkQ, Submodule.map_sup, Submodule.map_smul'', Submodule.map_subtype_top,
    Submodule.map_comap_subtype, inf_eq_right.mpr (toSubmodule_le_toSubmodule.mpr x.lattice_le),
    sup_comm]

/-- `L i` equals `I ^ i Λ₀ + Λ` exactly when the `i`-th step of the filtration of `Λ₀ ⧸ Λ` is the
`I`-adic one. -/
theorem step_eq_pow_smul_sup_iff {i : ℕ} :
    x.step i = I ^ i • Λ₀.toSubmodule ⊔ x.lattice.toSubmodule ↔ x.filtration.N i = I ^ i • ⊤ := by
  rw [← map_comap_pow_smul_top, step,
    (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff,
    (Submodule.comap_injective_of_surjective (Submodule.mkQ_surjective _)).eq_iff]

/-- The submodule `L i` contains `I ^ i Λ₀ + Λ`. -/
theorem pow_smul_sup_le_step (i : ℕ) :
    I ^ i • Λ₀.toSubmodule ⊔ x.lattice.toSubmodule ≤ x.step i := by
  rw [← x.map_comap_pow_smul_top]
  exact Submodule.map_mono (Submodule.comap_mono (x.filtration.pow_smul_top_le i))

/-- The lattice `Λ` is contained in every member of the chain. -/
theorem lattice_le_step (i : ℕ) : x.lattice.toSubmodule ≤ x.step i :=
  le_sup_right.trans (x.pow_smul_sup_le_step i)

/-- The chain reaches the lattice `Λ` at every index bounding all parts of `μ`. -/
theorem step_eq_of_forall_le {i : ℕ} (hi : ∀ j, μ j ≤ i) : x.step i = x.lattice.toSubmodule := by
  rw [step, x.filtration.N_eq_bot_of_forall_le i hi, Submodule.comap_bot, Submodule.ker_mkQ,
    Submodule.map_comap_subtype, inf_eq_right.mpr (toSubmodule_le_toSubmodule.mpr x.lattice_le)]

variable {x} in
/-- **The chain determines the point.** Two lattices with Demazure filtrations agree when all
members of their chains agree. -/
@[ext]
theorem ext {y : DemazureSublattice I μ Λ₀} (h : ∀ i, x.step i = y.step i) : x = y := by
  have hbot (j : ι) : μ j ≤ univ.sup μ := le_sup (mem_univ j)
  obtain ⟨Λ, hΛ, F⟩ := x
  obtain ⟨Λ', hΛ', G⟩ := y
  obtain rfl : Λ = Λ' := toSubmodule_injective
    ((step_eq_of_forall_le _ hbot).symm.trans ((h _).trans (step_eq_of_forall_le _ hbot)))
  refine congrArg _ (Ideal.DemazureFiltration.ext fun i ↦ ?_)
  exact (filtration_N_eq_map ⟨Λ, hΛ, F⟩ i).trans
    ((congrArg _ (congrArg _ (h i))).trans (filtration_N_eq_map ⟨Λ, hΛ, G⟩ i).symm)

/-- **The quotients of the chain are the graded pieces.** The quotient `L i ⧸ L (i + 1)` is the
`i`-th graded piece of the filtration of `Λ₀ ⧸ Λ`. -/
noncomputable def stepQuotientEquiv (i : ℕ) :
    (↥(x.step i) ⧸ (x.step (i + 1)).comap (x.step i).subtype) ≃ₗ[B] x.filtration.GradedPiece i :=
  (Submodule.subquotientEquivOfEq _ _ _ _ (step.eq_1 x (i + 1)) (step.eq_1 x i)).trans
    (subquotientEquiv (x.filtration.N i) (x.filtration.N (i + 1)))

/-- `stepQuotientEquiv` sends the class of a vector of `L i` to the class of its class in
`Λ₀ ⧸ Λ`. -/
@[simp]
theorem stepQuotientEquiv_mk (i : ℕ) (v : x.step i) :
    x.stepQuotientEquiv i (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨v, (mem_step_iff.mp v.property).1⟩,
        (mem_step_iff.mp v.property).2⟩ := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp (step.eq_1 x i ▸ hv)
  rw [stepQuotientEquiv, LinearEquiv.trans_apply, Submodule.subquotientEquivOfEq_mk]
  exact subquotientEquiv_mk (x.filtration.N i) (x.filtration.N (i + 1)) ⟨w, hw⟩

end Step

section OfSteps

variable {L : ℕ → Submodule B V} {Λ : ProjectiveLattice B K V}

omit [Fintype ι] in
private theorem toSubmodule_le_of_steps [Finite ι] (hL : ∀ i, L (i + 1) ≤ L i)
    (hΛ : ∀ i, (∀ j, μ j ≤ i) → L i = Λ.toSubmodule) (i : ℕ) : Λ.toSubmodule ≤ L i := by
  obtain ⟨m, hm⟩ := (Set.finite_range μ).bddAbove
  rw [← hΛ (max i m) fun j ↦ (hm ⟨j, rfl⟩).trans (le_max_right _ _)]
  exact antitone_nat_of_succ_le hL (le_max_left _ _)

private theorem steps_le (h₀ : L 0 = Λ₀.toSubmodule) (hL : ∀ i, L (i + 1) ≤ L i) (i : ℕ) :
    L i ≤ Λ₀.toSubmodule :=
  h₀ ▸ antitone_nat_of_succ_le hL (Nat.zero_le i)

variable (L Λ) (h₀ : L 0 = Λ₀.toSubmodule) (hL : ∀ i, L (i + 1) ≤ L i)
  (hI : ∀ i, I • L i ≤ L (i + 1)) (hΛ : ∀ i, (∀ j, μ j ≤ i) → L i = Λ.toSubmodule)
  (hfin : ∀ i, Module.Finite (B ⧸ I) ((B ⧸ I) ⊗[B] (↥(L i) ⧸ (L (i + 1)).comap (L i).subtype)))
  (hproj : ∀ i,
    Module.Projective (B ⧸ I) ((B ⧸ I) ⊗[B] (↥(L i) ⧸ (L (i + 1)).comap (L i).subtype)))
  (hrank : ∀ i 𝔭, rankAtStalk (R := B ⧸ I)
    ((B ⧸ I) ⊗[B] (↥(L i) ⧸ (L (i + 1)).comap (L i).subtype)) 𝔭 = #{j | i < μ j})

/-- **The point defined by a chain.** A chain of submodules `Λ₀ = L 0 ⊇ L 1 ⊇ ⋯` with
`I • L i ⊆ L (i + 1)` that equals a lattice `Λ` at every index bounding all parts of `μ`, and whose
quotients `L i ⧸ L (i + 1)` are finite projective over `B ⧸ I` of rank `#{j | i < μ j}`, defines a
Demazure filtration of type `μ` of `Λ₀ ⧸ Λ`. As in `Ideal.DemazureFiltration`, the conditions on the
quotients are stated for their base change to `B ⧸ I`, which is the quotient itself. -/
noncomputable def ofSteps : DemazureSublattice I μ Λ₀ :=
  let N i : Submodule B (RelQuotient Λ₀ Λ) :=
    ((L i).comap Λ₀.toSubmodule.subtype).map (Submodule.mkQ _)
  have hN i : ((N i).comap (Submodule.mkQ _)).map Λ₀.toSubmodule.subtype = L i :=
    map_comap_mkQ_map_comap (toSubmodule_le_of_steps hL hΛ i) (steps_le h₀ hL i)
  have e i : (B ⧸ I) ⊗[B] (↥(L i) ⧸ (L (i + 1)).comap (L i).subtype) ≃ₗ[B ⧸ I]
      (B ⧸ I) ⊗[B] (↥(N i) ⧸ (N (i + 1)).comap (N i).subtype) :=
    ((Submodule.subquotientEquivOfEq _ _ _ _ (hN (i + 1)).symm (hN i).symm).trans
      (subquotientEquiv (N i) (N (i + 1)))).baseChange B (B ⧸ I)
  { lattice := Λ
    lattice_le := toSubmodule_le_toSubmodule.mp
      ((toSubmodule_le_of_steps hL hΛ 0).trans (steps_le h₀ hL 0))
    filtration :=
      { N := N
        mono i := Submodule.map_mono (Submodule.comap_mono (hL i))
        smul_le i := by
          rw [← Submodule.map_smul'']
          exact Submodule.map_mono ((Submodule.smul_comap_le_comap_smul _ _ _).trans
            (Submodule.comap_mono (hI i)))
        N_zero := by simp [N, h₀]
        N_eq_bot_of_forall_le i hi := by simp [N, hΛ i hi]
        finite_gr i := have := hfin i; .equiv (e i)
        projective_gr i := have := hproj i; .of_equiv (e i)
        rankAtStalk_gr i 𝔭 :=
          (congrFun (rankAtStalk_eq_of_equiv (e i).symm) 𝔭).trans (hrank i 𝔭) } }

/-- The lattice of the point defined by a chain is the last member of the chain. -/
@[simp]
theorem lattice_ofSteps : (ofSteps L Λ h₀ hL hI hΛ hfin hproj hrank).lattice = Λ :=
  (rfl)

/-- The chain of the point defined by a chain is the given one. -/
@[simp]
theorem step_ofSteps (i : ℕ) : (ofSteps L Λ h₀ hL hI hΛ hfin hproj hrank).step i = L i :=
  map_comap_mkQ_map_comap (toSubmodule_le_of_steps hL hΛ i) (steps_le h₀ hL i)

end OfSteps

section Fiber

variable {Λ : ProjectiveLattice B K V}

/-- **The points over a fixed lattice.** For `Λ ⊆ Λ₀`, the points with underlying lattice `Λ` are
the Demazure filtrations of type `μ` of `Λ₀ ⧸ Λ`. -/
def fiberEquiv (h : Λ ≤ Λ₀) :
    {x : DemazureSublattice I μ Λ₀ // x.lattice = Λ} ≃
      I.DemazureFiltration μ (RelQuotient Λ₀ Λ) where
  toFun x := x.property ▸ x.val.filtration
  invFun F := ⟨⟨Λ, h, F⟩, rfl⟩
  left_inv := by rintro ⟨x, rfl⟩; rfl
  right_inv _ := rfl

/-- The filtration attached to a point over `Λ` has the images of the members of the chain as its
steps. -/
theorem fiberEquiv_apply_N (h : Λ ≤ Λ₀) (x : {x : DemazureSublattice I μ Λ₀ // x.lattice = Λ})
    (i : ℕ) : (fiberEquiv h x).N i =
      ((x.val.step i).comap Λ₀.toSubmodule.subtype).map (Submodule.mkQ _) := by
  obtain ⟨x, rfl⟩ := x
  exact x.filtration_N_eq_map i

@[simp]
theorem coe_fiberEquiv_symm_apply (h : Λ ≤ Λ₀) (F : I.DemazureFiltration μ (RelQuotient Λ₀ Λ)) :
    ((fiberEquiv h).symm F).val = ⟨Λ, h, F⟩ :=
  (rfl)

/-- **Uniqueness over the exact type.** If the `I`-adic filtration of `Λ₀ ⧸ Λ` is a Demazure
filtration of type `μ`, then exactly one point has underlying lattice `Λ`. Its chain is
`I ^ i Λ₀ + Λ` (`TauCeti.ProjectiveLattice.DemazureSublattice.step_eq_pow_smul_sup_iff`). -/
theorem existsUnique_lattice_eq (h : Λ ≤ Λ₀) (F : I.DemazureFiltration μ (RelQuotient Λ₀ Λ))
    (hF : ∀ i, F.N i = I ^ i • ⊤) : ∃! x : DemazureSublattice I μ Λ₀, x.lattice = Λ := by
  refine ⟨⟨Λ, h, F⟩, rfl, ?_⟩
  rintro ⟨_, _, G⟩ rfl
  exact congrArg _ (G.eq_of_forall_N_eq_pow_smul_top F hF)

end Fiber

section AwayNatCast

variable {B B' B'' : Type*} [CommRing B] [CommRing B'] [CommRing B''] {n : ℕ} {κ : Type*} [Finite κ]
  [FaithfulSMul B' (Localization.Away (n : B'))]
  {Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (κ → Localization.Away (n : B))}
  {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (κ → Localization.Away (n : B'))}

/-- If `B'` embeds in `B'[1/n]`, then `B' ⊗[B] (n) → B' ⊗[B] B` is injective for every algebra
structure of `B'` over `B`. -/
private theorem lTensor_subtype_span_natCast_injective [Algebra B B'] :
    Function.Injective ((Ideal.span {(n : B)}).subtype.lTensor B') := by
  refine (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2
    (IsSMulRegular.span_singleton_subtype_rTensor_injective ?_)
  refine .of_right_eq_zero_of_smul fun b hb ↦
    FaithfulSMul.algebraMap_injective B' (Localization.Away (n : B')) ?_
  rw [Algebra.smul_def, map_natCast] at hb
  rw [map_zero, ← (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : B'))
    (n : B')).mul_right_eq_zero, ← map_mul, hb, map_zero]

/-- **Base change of lattices with a Demazure filtration.** Let `f : B →+* B'` be a ring map such
that `n` is a nonzerodivisor of `B'`, and let `Λ₀'` be the base change of `Λ₀` along `f`. A lattice
`Λ ⊆ Λ₀` with a Demazure filtration of `Λ₀ ⧸ Λ` for `(n)` goes to its base change, with the base
change of the filtration to `B' ⊗[B] (Λ₀ ⧸ Λ)`, which is the quotient of `Λ₀'` by the base change of
`Λ`. The chain of the base change consists of the `B'`-spans of the images of the members of the
chain (`TauCeti.ProjectiveLattice.DemazureSublattice.step_awayNatCastBaseChange`). -/
noncomputable def awayNatCastBaseChange (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀')
    (x : DemazureSublattice (Ideal.span {(n : B)}) μ Λ₀) :
    DemazureSublattice (Ideal.span {(n : B')}) μ Λ₀' where
  lattice := x.lattice.awayNatCastBaseChange f
  lattice_le := h ▸ awayNatCastBaseChange_mono f x.lattice_le
  filtration := h ▸
    letI := f.toAlgebra
    Ideal.DemazureFiltration.congr (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
      (relQuotientAwayNatCastBaseChangeEquiv f x.lattice_le)
      (x.filtration.baseChange B' lTensor_subtype_span_natCast_injective)

variable (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀')
  (x : DemazureSublattice (Ideal.span {(n : B)}) μ Λ₀)

@[simp]
theorem lattice_awayNatCastBaseChange :
    (x.awayNatCastBaseChange f h).lattice = x.lattice.awayNatCastBaseChange f :=
  (rfl)

/-- The members of the chain of a base change are the `B'`-spans of the images of the members of the
chain. -/
@[simp]
theorem step_awayNatCastBaseChange (i : ℕ) : (x.awayNatCastBaseChange f h).step i =
    Submodule.span B' ((Localization.awayNatCastMap n f).compLeft κ '' x.step i) := by
  subst h
  let := f.toAlgebra
  -- The class of the image of a vector `v` of `Λ₀` comes from `1 ⊗ [v]`.
  have hmk (v : Λ₀.toSubmodule) : relQuotientAwayNatCastBaseChangeEquiv f x.lattice_le
      (1 ⊗ₜ Submodule.Quotient.mk v) = Submodule.Quotient.mk
        ⟨(Localization.awayNatCastMap n f).compLeft κ v,
          compLeft_mem_awayNatCastBaseChange f v.property⟩ := by
    simp
  have hN : (x.awayNatCastBaseChange f rfl).filtration.N i =
      ((x.filtration.N i).baseChange B').map
        (relQuotientAwayNatCastBaseChangeEquiv f x.lattice_le).toLinearMap := by
    exact (Ideal.DemazureFiltration.congr_N _ _ _ i).trans
      (congrArg _ (Ideal.DemazureFiltration.baseChange_N _ _ i))
  set S := Submodule.span B' ((Localization.awayNatCastMap n f).compLeft κ '' x.step i)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · -- The span `S` contains the base change of `Λ`, so it is enough to compare images in the
    -- quotient by it, where the step is spanned by the classes of the images of `L i`.
    have hle : (x.lattice.awayNatCastBaseChange f).toSubmodule ≤ S := by
      rw [toSubmodule_awayNatCastBaseChange, ← coe_toSubmodule]
      exact Submodule.span_mono (Set.image_mono (x.lattice_le_step i))
    have hle' : S ≤ (Λ₀.awayNatCastBaseChange f).toSubmodule := by
      rw [toSubmodule_awayNatCastBaseChange, ← coe_toSubmodule]
      exact Submodule.span_mono (Set.image_mono (x.step_le i))
    rw [← map_comap_mkQ_map_comap hle hle', step, hN, Submodule.baseChange_eq_span,
      Submodule.map_span]
    refine Submodule.map_mono (Submodule.comap_mono (Submodule.span_le.mpr ?_))
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨_, Submodule.subset_span ⟨v, mem_step_iff.mpr ⟨v.property, hm⟩, rfl⟩, (hmk v).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hv₀, hv⟩ := mem_step_iff.mp hv
    refine mem_step_iff.mpr ⟨compLeft_mem_awayNatCastBaseChange f hv₀, ?_⟩
    rw [hN]
    exact ⟨_, Submodule.tmul_mem_baseChange_of_mem 1 hv, hmk ⟨v, hv₀⟩⟩

/-- Base change along the identity is the identity. -/
@[simp]
theorem awayNatCastBaseChange_id [FaithfulSMul B (Localization.Away (n : B))] :
    x.awayNatCastBaseChange (.id B) (Λ₀.awayNatCastBaseChange_id) = x := by
  ext1 i
  rw [step_awayNatCastBaseChange, Localization.coe_compLeft_awayNatCastMap_id, Set.image_id,
    Submodule.span_eq]

/-- Base change along `g ∘ f` is base change along `f` followed by base change along `g`. -/
theorem awayNatCastBaseChange_comp [FaithfulSMul B'' (Localization.Away (n : B''))]
    {Λ₀'' : ProjectiveLattice B'' (Localization.Away (n : B''))
      (κ → Localization.Away (n : B''))} (g : B' →+* B'')
    (h' : Λ₀'.awayNatCastBaseChange g = Λ₀'') :
    x.awayNatCastBaseChange (g.comp f)
        ((Λ₀.awayNatCastBaseChange_comp f g).trans ((congrArg _ h).trans h')) =
      (x.awayNatCastBaseChange f h).awayNatCastBaseChange g h' := by
  ext1 i
  simp only [step_awayNatCastBaseChange]
  exact Localization.span_compLeft_awayNatCastMap_comp_image n f g κ _

end AwayNatCast

end DemazureSublattice

end TauCeti.ProjectiveLattice
