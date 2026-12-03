/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.IntermediateField
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed.BaseChange
public import TauCeti.Topology.Algebra.IntermediateField

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.Lemmas
import TauCeti.LinearAlgebra.Matrix.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField
import TauCeti.RepresentationTheory.Continuous.IntegralModel.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Subfield

/-!
# Coefficient-field and integral descent for continuous representations

Let `Γ` be a compact Baire group with separately continuous multiplication
(`SeparatelyContinuousMul Γ`; continuous inversion is not required for matrix or integral descent,
and is needed only for object and diagram descent below) and `ℓ` a prime. Every continuous matrix
representation `ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)` has its image contained in `GL ι E` for a single
finite extension `E / ℚ_[ℓ]` inside `PadicAlgCl ℓ`, which may be chosen to contain any prescribed
finite intermediate field `K`.

The proof is a Baire-category argument: the finite subextensions `E` of `PadicAlgCl ℓ / ℚ_[ℓ]`
are countably many (`PadicAlgCl.countable_finiteDimensional`) and closed
(`Submodule.isClosed_of_finiteDimensional`), so the closed subgroups `H_E = ρ⁻¹(GL ι E)` form a
countable closed cover of the compact Baire group `Γ`. One `H_{E₀}` therefore has nonempty
interior, hence is open of finite index in `Γ`; adjoining the finitely many matrix entries of
coset representatives to `E₀ ⊔ K` yields a finite extension `E` containing `ρ(Γ)`.

Using the framed-representation API in
`TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed` (`TauCeti.ContinuousRep.ofFramed`,
`TauCeti.ContinuousRep.ofFramedCongr`, `TauCeti.ContinuousRep.frame`,
`TauCeti.ContinuousRep.ofFramedFrameIso`, `TauCeti.ContinuousRep.framedMap`), the bridges in
`TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed.BaseChange`, and integral models in
`TauCeti.RepresentationTheory.Continuous.IntegralModel.Matrix`, we deduce:
* **Abstract Baire descent** (`TauCeti.ContinuousRep.baire_descent_of_countable`) for any compact
  Baire group with separately continuous multiplication (no continuous inversion needed) and any
  algebraic extension with countably many closed finite subextensions, specialized to `PadicAlgCl ℓ`
  in `TauCeti.ContinuousRep.baire_descent`.
* **Simultaneous descent of finite diagrams**
  (`TauCeti.ContinuousRep.exists_descent_family_of_countable`,
  `TauCeti.ContinuousRep.exists_descent_family`) and of a single representation
  (`TauCeti.ContinuousRep.exists_descent_of_countable`, `TauCeti.ContinuousRep.exists_descent`)
  for finite-dimensional continuous representations of a compact Baire group with separately
  continuous multiplication and continuous inversion (`ContinuousInv Γ`) carrying the module
  topology (`IsModuleTopology`), with the descent isomorphism holding for any module topology on
  the base-changed spaces. Together with `TauCeti.RepresentationTheory.Descent`, this descends
  finite diagrams of finite-dimensional continuous representations over `PadicAlgCl ℓ` carrying the
  module topology to a common finite extension of `ℚ_[ℓ]`, and descends intertwining maps between
  base changes of representations.
* **Integral descent** (`TauCeti.ContinuousRep.exists_integral_conj_GL`): assuming only separately
  continuous multiplication (without continuous inversion), combining `baire_descent` with
  `TauCeti.ContinuousRep.exists_basis_monoidHom_GL` over the resulting finite extension `E / ℚ_[ℓ]`
  shows every continuous `ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)` is conjugate into `GL ι 𝒪[E]`, i.e., to
  matrices with entries in `E` of norm at most `1`.

## Main results

* `TauCeti.ContinuousRep.baire_descent_of_countable`
* `TauCeti.ContinuousRep.baire_descent`
* `TauCeti.ContinuousRep.exists_descent_family_of_countable`
* `TauCeti.ContinuousRep.exists_descent_of_countable`
* `TauCeti.ContinuousRep.exists_descent_family`
* `TauCeti.ContinuousRep.exists_descent`
* `TauCeti.ContinuousRep.exists_integral_conj_GL`

## References

* G. Böckle, M. Harris, C. Khare and J. A. Thorne, *$\hat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Acta Math. 223 (2019), Theorem 4.8.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §6.2, Proposition 6.8.
* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, §2.1.
-/

public section

open Matrix IntermediateField ValuativeRel
open scoped TensorProduct Topology

namespace TauCeti.ContinuousRep

section BaireDescent

/-- The subgroup of elements whose image matrices have all entries in a subfield `E`. -/
private def entriesSubgroup {Γ L S ι : Type*} [Group Γ] [Field L] [SetLike S L]
    [SubfieldClass S L] [Fintype ι] [DecidableEq ι] (ρ : Γ →* GL ι L) (E : S) : Subgroup Γ :=
  (Matrix.GeneralLinearGroup.map (n := ι) (SubringClass.subtype E)).range.comap ρ

/-- **Abstract Baire-category descent for continuous matrix representations.** If `Γ` is a
compact Baire group with separately continuous multiplication (no continuous inversion is required)
and `L / K` is an algebraic field extension whose finite intermediate fields are countably many and
closed in `L`, then every continuous `ρ : Γ →ₜ* GL ι L` has entries in a single finite
intermediate field containing any prescribed finite `K₀`. -/
theorem baire_descent_of_countable
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    [CompactSpace Γ] [BaireSpace Γ]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [TopologicalSpace L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L))
    (ρ : Γ →ₜ* GL ι L)
    (K₀ : IntermediateField K L) [FiniteDimensional K K₀] :
    ∃ E : IntermediateField K L, K₀ ≤ E ∧ FiniteDimensional K E ∧
      ∀ (g : Γ) (i j : ι), (ρ g : Matrix ι ι L) i j ∈ E := by
  let S := {E : IntermediateField K L | FiniteDimensional K E}
  have : Countable S := hcount.to_subtype
  let H (E : S) : Subgroup Γ := entriesSubgroup (ρ : Γ →* GL ι L) E.val
  have hHclosed (E : S) : IsClosed (H E : Set Γ) :=
    (Matrix.GeneralLinearGroup.isClosed_range_map_subtype (hclosed E.val E.property)).preimage
      (map_continuous ρ)
  have hcover : (⋃ E : S, (H E : Set Γ)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    let s : Set L := Set.range fun p : ι × ι ↦ (ρ g : Matrix ι ι L) p.1 p.2
    have : Finite s := Set.finite_range _
    refine Set.mem_iUnion.mpr ⟨⟨IntermediateField.adjoin K s,
      IntermediateField.finiteDimensional_adjoin fun x _ ↦
        (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, ?_⟩
    exact (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff_of_subfield _ (ρ g)).mpr fun i j ↦
      IntermediateField.subset_adjoin K s ⟨(i, j), rfl⟩
  -- By Baire category, some `H E₀` has nonempty interior, hence is open of finite index.
  obtain ⟨E₀, ⟨x, hx⟩⟩ := nonempty_interior_of_iUnion_of_closed hHclosed hcover
  have hopen : IsOpen (H E₀ : Set Γ) :=
    (H E₀).isOpen_of_mem_nhds (g := x) (mem_interior_iff_mem_nhds.mp hx)
  have : Finite (Γ ⧸ H E₀) := (H E₀).quotient_finite_of_isOpen hopen
  let T : Set L := Set.range fun p : (Γ ⧸ H E₀) × ι × ι ↦
    (ρ (Quotient.out p.1) : Matrix ι ι L) p.2.1 p.2.2
  have : Finite T := Set.finite_range _
  have : FiniteDimensional K E₀.val := E₀.property
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦
      (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let E : IntermediateField K L := K₀ ⊔ E₀.val ⊔ IntermediateField.adjoin K T
  refine ⟨E, le_sup_of_le_left le_sup_left, inferInstance, fun g i j ↦ ?_⟩
  let q : Γ ⧸ H E₀ := QuotientGroup.mk g
  let r : Γ := Quotient.out q
  have hrg : r⁻¹ * g ∈ H E₀ := by
    rw [← QuotientGroup.eq]
    exact Quotient.out_eq q
  have hrg' :=
    (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff_of_subfield E₀.val (ρ (r⁻¹ * g))).mp hrg
  rw [← mul_inv_cancel_left r g, map_mul, Units.val_mul, Matrix.mul_apply]
  refine E.sum_mem fun k _ ↦ E.mul_mem ?_ ?_
  · exact (le_sup_right : IntermediateField.adjoin K T ≤ E)
      (IntermediateField.subset_adjoin K T ⟨(q, i, k), rfl⟩)
  · exact (le_sup_of_le_left le_sup_right : E₀.val ≤ E) (hrg' k j)

/-- **Coefficient-field descent from `PadicAlgCl ℓ`.** Every continuous matrix representation
`ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)` of a compact Baire group with separately continuous multiplication
(no continuous inversion is required) has entries in a single finite extension `E / ℚ_[ℓ]`
containing any prescribed finite intermediate field `K`. -/
theorem baire_descent {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    [CompactSpace Γ] [BaireSpace Γ] (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ))
    (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] K] :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), K ≤ E ∧ FiniteDimensional ℚ_[ℓ] E ∧
      ∀ (g : Γ) (i j : ι), (ρ g : Matrix ι ι (PadicAlgCl ℓ)) i j ∈ E :=
  baire_descent_of_countable (PadicAlgCl.countable_finiteDimensional ℓ)
    (fun E _ ↦ E.toSubmodule.isClosed_of_finiteDimensional) ρ K

end BaireDescent

section DiagramDescent

/-- **Single-object descent isomorphism.** Given a continuous representation `ρ` over `L` whose
matrix entries in a basis `b` lie in `E : IntermediateField K L`, its lift
`ofFramed ((frame b ρ).liftGLOfMem E hmem)` base-changed back to `L` is continuously isomorphic to
`ρ`. -/
private noncomputable def descentObjectIso {Γ K L V ι : Type*}
    [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
    [Field K] [Field L] [Algebra K L] [TopologicalSpace L] [IsTopologicalRing L]
    [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsModuleTopology L V]
    [Fintype ι] [DecidableEq ι]
    (ρ : ContinuousRep Γ L V) (b : Module.Basis ι L V) (E : IntermediateField K L)
    (hmem : ∀ (g : Γ) (r c : ι), (frame b ρ g : Matrix ι ι L) r c ∈ E)
    [TopologicalSpace (L ⊗[E] (ι → E))] [IsModuleTopology L (L ⊗[E] (ι → E))] :
    ((ofFramed ((frame b ρ).liftGLOfMem E hmem)).baseChange L).Iso ρ :=
  have hcomp :
      framedMap (algebraMap E L) (continuous_algebraMap E L)
        ((frame b ρ).liftGLOfMem E hmem) = frame b ρ := by
    have hsub : (algebraMap E L : E →+* L) = SubringClass.subtype E :=
      Subfield.algebraMap_ofSubfield (s := E.toSubfield)
    simp [hsub]
  ((baseChangeOfGLIso L ((frame b ρ).liftGLOfMem E hmem)).trans (ofFramedCongr hcomp)).trans
    (ofFramedFrameIso b ρ)

private theorem descentObjectIso_apply {Γ K L V ι : Type*}
    [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
    [Field K] [Field L] [Algebra K L] [TopologicalSpace L] [IsTopologicalRing L]
    [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsModuleTopology L V]
    [Fintype ι] [DecidableEq ι]
    (ρ : ContinuousRep Γ L V) (b : Module.Basis ι L V) (E : IntermediateField K L)
    (hmem : ∀ (g : Γ) (r c : ι), (frame b ρ g : Matrix ι ι L) r c ∈ E)
    [TopologicalSpace (L ⊗[E] (ι → E))] [IsModuleTopology L (L ⊗[E] (ι → E))]
    (x : L ⊗[E] (ι → E)) :
    descentObjectIso ρ b E hmem x = b.equivFun.symm (TensorProduct.piScalarRight E L L ι x) := by
  simp only [descentObjectIso, Iso.trans_apply, baseChangeOfGLIso_apply, ofFramedCongr_apply,
    ofFramedFrameIso_apply]

/-- **Single-morphism descent.** Given a matrix `ME` over `E` lifting the matrix of an intertwining
map `f : ρ₁ → ρ₂` in bases `b₁`, `b₂`, `Matrix.mulVecLin ME` intertwines the descended matrix
representations `ofFramed ((frame b₁ ρ₁).liftGLOfMem E h₁)` and
`ofFramed ((frame b₂ ρ₂).liftGLOfMem E h₂)`. -/
private noncomputable def descentIntertwiningMap {Γ K L V₁ V₂ ι₁ ι₂ : Type*}
    [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
    [Field K] [Field L] [Algebra K L] [TopologicalSpace L] [IsTopologicalRing L]
    [AddCommGroup V₁] [Module L V₁] [TopologicalSpace V₁] [IsModuleTopology L V₁]
    [AddCommGroup V₂] [Module L V₂] [TopologicalSpace V₂] [IsModuleTopology L V₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : ContinuousRep Γ L V₁) (ρ₂ : ContinuousRep Γ L V₂)
    (b₁ : Module.Basis ι₁ L V₁) (b₂ : Module.Basis ι₂ L V₂)
    (f : Representation.IntertwiningMap ρ₁.toRepresentation ρ₂.toRepresentation)
    (E : IntermediateField K L)
    (h₁ : ∀ (g : Γ) (r c : ι₁), (frame b₁ ρ₁ g : Matrix ι₁ ι₁ L) r c ∈ E)
    (h₂ : ∀ (g : Γ) (r c : ι₂), (frame b₂ ρ₂ g : Matrix ι₂ ι₂ L) r c ∈ E)
    (ME : Matrix ι₂ ι₁ E)
    (hME : ME.map (algebraMap E L) = LinearMap.toMatrix b₁ b₂ f.toLinearMap) :
    Representation.IntertwiningMap
      (ofFramed ((frame b₁ ρ₁).liftGLOfMem E h₁)).toRepresentation
      (ofFramed ((frame b₂ ρ₂).liftGLOfMem E h₂)).toRepresentation where
  toLinearMap := Matrix.mulVecLin ME
  isIntertwining' g := by
    have hmat :
        ME.map (algebraMap E L) *
            (((frame b₁ ρ₁).liftGLOfMem E h₁ g : Matrix ι₁ ι₁ E)).map (algebraMap E L) =
          (((frame b₂ ρ₂).liftGLOfMem E h₂ g : Matrix ι₂ ι₂ E)).map (algebraMap E L) *
            ME.map (algebraMap E L) := by
      have hcomm := congrArg (LinearMap.toMatrix b₁ b₂) (f.isIntertwining' g)
      rw [LinearMap.toMatrix_comp b₁ b₁ b₂, LinearMap.toMatrix_comp b₁ b₂ b₂] at hcomm
      rw [hME]
      have hsub : (algebraMap E L : E →+* L) = SubringClass.subtype E :=
        Subfield.algebraMap_ofSubfield (s := E.toSubfield)
      simpa only [hsub, SubringClass.coe_subtype,
        ContinuousMonoidHom.map_subtype_liftGLOfMem_matrix, coe_frame_apply,
        coe_toRepresentation] using hcomm
    exact LinearMap.ext fun v ↦ by
      simpa only [LinearMap.comp_apply, coe_toRepresentation, ofFramed_apply,
        Matrix.mulVecLin_apply] using
        LinearMap.congr_fun
          (Matrix.mulVecLin_comp_eq_of_map_mul_eq (RingHom.injective (algebraMap E L)) hmat) v

/-- **Abstract simultaneous descent of a finite diagram of continuous representations.** Let `Γ`
be a compact Baire group with separately continuous multiplication and continuous inversion (unlike
matrix descent above, continuous inversion is required here and in the object/diagram descent
theorems below) and `L / K` an algebraic field extension with a ring topology on `L` such that the
finite intermediate fields of `L / K` are countably many and closed in `L`. Any finite family of
finite-dimensional continuous representations of `Γ` over `L` carrying the `L`-module topology
(`IsModuleTopology L (V a)`), together with finitely many intertwining maps between them, descends
to a single finite intermediate field `E` containing any prescribed finite `K₀`. The descent
isomorphisms hold for any `L`-module topology (`IsModuleTopology L`) on the base-changed spaces
`L ⊗[E] (Fin _ → E)`. -/
theorem exists_descent_family_of_countable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [ContinuousInv Γ] [CompactSpace Γ] [BaireSpace Γ]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [TopologicalSpace L] [IsTopologicalRing L]
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L))
    {α β : Type*} [Finite α] [Finite β]
    {V : α → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module L (V a)]
    [∀ a, FiniteDimensional L (V a)]
    [∀ a, TopologicalSpace (V a)] [∀ a, IsModuleTopology L (V a)]
    (ρ : ∀ a : α, ContinuousRep Γ L (V a))
    {src dst : β → α}
    (f : ∀ j : β, Representation.IntertwiningMap
      (ρ (src j)).toRepresentation (ρ (dst j)).toRepresentation)
    (K₀ : IntermediateField K L) [FiniteDimensional K K₀] :
    ∃ (E : IntermediateField K L) (_ : FiniteDimensional K E)
      (ρE : ∀ a : α, ContinuousRep Γ E (Fin (Module.finrank L (V a)) → E))
      (fE : ∀ j : β, Representation.IntertwiningMap
        (ρE (src j)).toRepresentation (ρE (dst j)).toRepresentation),
      K₀ ≤ E ∧
        ∀ [∀ a, TopologicalSpace (L ⊗[E] (Fin (Module.finrank L (V a)) → E))]
          [∀ a, IsModuleTopology L (L ⊗[E] (Fin (Module.finrank L (V a)) → E))],
          ∃ e : ∀ a : α, ((ρE a).baseChange L).Iso (ρ a),
            ∀ (j : β) (x),
              e (dst j) ((fE j).baseChange L x) = f j (e (src j) x) := by
  -- 1. Descend each object representation via Baire category and adjoin morphism matrix entries.
  let b (a : α) := Module.finBasis L (V a)
  choose Eobj _ hfinObj hmemObj using fun a ↦
    baire_descent_of_countable hcount hclosed (frame (b a) (ρ a)) K₀
  let M (j : β) := LinearMap.toMatrix (b (src j)) (b (dst j)) (f j).toLinearMap
  let Emor (j : β) : IntermediateField K L :=
    IntermediateField.adjoin K (Set.range fun p : _ × _ ↦ M j p.1 p.2)
  have hfinMor (j : β) : FiniteDimensional K (Emor j) := by
    have : Finite (Set.range fun p : _ × _ ↦ M j p.1 p.2) := Set.finite_range _
    exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  -- 2. Take the finite compositum `E` containing `K₀`, all `Eobj a`, and all `Emor j`.
  let E : IntermediateField K L := K₀ ⊔ (⨆ a, Eobj a) ⊔ (⨆ j, Emor j)
  have hmemE (a : α) (g : Γ) (r c : Fin (Module.finrank L (V a))) :
      (frame (b a) (ρ a) g : Matrix _ _ L) r c ∈ E :=
    le_sup_of_le_left (le_sup_of_le_right (le_iSup Eobj a)) (hmemObj a g r c)
  let ρE (a : α) : ContinuousRep Γ E (Fin (Module.finrank L (V a)) → E) :=
    ofFramed ((frame (b a) (ρ a)).liftGLOfMem E (hmemE a))
  -- 3. Lift each intertwining matrix to `E` and verify equivariance topology-freely.
  have hmorE (j : β) : Emor j ≤ E := le_trans (le_iSup Emor j) le_sup_right
  let ME (j : β) : Matrix _ _ E := Matrix.of fun r c ↦
    ⟨M j r c, hmorE j (IntermediateField.subset_adjoin K _ ⟨(r, c), rfl⟩)⟩
  have hME (j : β) : (ME j).map (algebraMap E L) = M j := by
    ext r c
    simp only [Matrix.map_apply, ME, Matrix.of_apply, IntermediateField.algebraMap_apply]
  let fE (j : β) := descentIntertwiningMap (ρ (src j)) (ρ (dst j)) (b (src j)) (b (dst j))
    (f j) E (hmemE (src j)) (hmemE (dst j)) (ME j) (hME j)
  -- 4. Package the descent isomorphisms for any `L`-module topology on the base-changed spaces.
  refine ⟨E, inferInstance, ρE, fE, le_sup_of_le_left le_sup_left, ?_⟩
  intro _ _
  refine ⟨fun a ↦ descentObjectIso (ρ a) (b a) E (hmemE a), fun j x ↦ ?_⟩
  rw [descentObjectIso_apply, descentObjectIso_apply]
  simpa only [fE, descentIntertwiningMap, ← Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_baseChange] using
    TensorProduct.piScalarRight_equivFun_intertwining (b (src j)) (b (dst j))
      (f j).toLinearMap (ME j) (hME j) x

/-- **Abstract object descent for a continuous representation.** Under the hypotheses of
`exists_descent_family_of_countable` (in particular, a compact Baire group with separately
continuous multiplication and continuous inversion), every finite-dimensional continuous
representation `ρ` over `L` carrying the `L`-module topology (`IsModuleTopology L V`) descends to a
finite intermediate field `E` containing any prescribed finite `K₀`, with the descent isomorphism
holding for any `L`-module topology on `L ⊗[E] (Fin _ → E)`. -/
theorem exists_descent_of_countable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [ContinuousInv Γ] [CompactSpace Γ] [BaireSpace Γ]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [TopologicalSpace L] [IsTopologicalRing L]
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L))
    {V : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [TopologicalSpace V] [IsModuleTopology L V]
    (ρ : ContinuousRep Γ L V)
    (K₀ : IntermediateField K L) [FiniteDimensional K K₀] :
    ∃ (E : IntermediateField K L) (_ : FiniteDimensional K E)
      (ρE : ContinuousRep Γ E (Fin (Module.finrank L V) → E)),
      K₀ ≤ E ∧
        ∀ [TopologicalSpace (L ⊗[E] (Fin (Module.finrank L V) → E))]
          [IsModuleTopology L (L ⊗[E] (Fin (Module.finrank L V) → E))],
          Nonempty ((ρE.baseChange L).Iso ρ) := by
  obtain ⟨E, hfinE, ρE, _, hKE, he⟩ := exists_descent_family_of_countable hcount hclosed
    (α := Unit) (β := Empty) (V := fun _ ↦ V) (fun _ ↦ ρ) (src := Empty.elim) (dst := Empty.elim)
    (fun j ↦ j.elim) K₀
  refine ⟨E, hfinE, ρE (), hKE, ?_⟩
  intro hT hM
  obtain ⟨e, _⟩ := @he (fun _ ↦ hT) (fun _ ↦ hM)
  exact ⟨e ()⟩

/-- **Simultaneous descent of a finite diagram of continuous representations over `PadicAlgCl ℓ`.**
Any finite family of finite-dimensional continuous representations of a compact Baire group `Γ`
with separately continuous multiplication and continuous inversion over `PadicAlgCl ℓ` carrying the
module topology (`IsModuleTopology (PadicAlgCl ℓ) (V a)`), together with finitely many
intertwining maps between them, descends to a single finite extension `E / ℚ_[ℓ]` containing any
prescribed finite intermediate field `K`, with the descent isomorphisms holding for any module
topology on the base-changed spaces. -/
theorem exists_descent_family {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [ContinuousInv Γ] [CompactSpace Γ] [BaireSpace Γ]
    (ℓ : ℕ) [Fact ℓ.Prime] {α β : Type*} [Finite α] [Finite β]
    {V : α → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module (PadicAlgCl ℓ) (V a)]
    [∀ a, FiniteDimensional (PadicAlgCl ℓ) (V a)]
    [∀ a, TopologicalSpace (V a)] [∀ a, IsModuleTopology (PadicAlgCl ℓ) (V a)]
    (ρ : ∀ a : α, ContinuousRep Γ (PadicAlgCl ℓ) (V a))
    {src dst : β → α}
    (f : ∀ j : β, Representation.IntertwiningMap
      (ρ (src j)).toRepresentation (ρ (dst j)).toRepresentation)
    (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] K] :
    ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E)
      (ρE : ∀ a : α, ContinuousRep Γ E (Fin (Module.finrank (PadicAlgCl ℓ) (V a)) → E))
      (fE : ∀ j : β, Representation.IntertwiningMap
        (ρE (src j)).toRepresentation (ρE (dst j)).toRepresentation),
      K ≤ E ∧
        ∀ [∀ a, TopologicalSpace ((PadicAlgCl ℓ) ⊗[E]
            (Fin (Module.finrank (PadicAlgCl ℓ) (V a)) → E))]
          [∀ a, IsModuleTopology (PadicAlgCl ℓ) ((PadicAlgCl ℓ) ⊗[E]
            (Fin (Module.finrank (PadicAlgCl ℓ) (V a)) → E))],
          ∃ e : ∀ a : α, ((ρE a).baseChange (PadicAlgCl ℓ)).Iso (ρ a),
            ∀ (j : β) (x),
              e (dst j) ((fE j).baseChange (PadicAlgCl ℓ) x) = f j (e (src j) x) :=
  exists_descent_family_of_countable (PadicAlgCl.countable_finiteDimensional ℓ)
    (fun E _ ↦ E.toSubmodule.isClosed_of_finiteDimensional) ρ f K

/-- **Object descent for a continuous representation over `PadicAlgCl ℓ`.** Every
finite-dimensional continuous representation of a compact Baire group with separately continuous
multiplication and continuous inversion over `PadicAlgCl ℓ` carrying the module topology
(`IsModuleTopology (PadicAlgCl ℓ) V`) descends to a finite extension `E / ℚ_[ℓ]` containing any
prescribed finite `K`, with the descent isomorphism holding for any module topology on the
base-changed space. -/
theorem exists_descent {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [ContinuousInv Γ] [CompactSpace Γ] [BaireSpace Γ]
    (ℓ : ℕ) [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [FiniteDimensional (PadicAlgCl ℓ) V] [TopologicalSpace V] [IsModuleTopology (PadicAlgCl ℓ) V]
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V)
    (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] K] :
    ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E)
      (ρE : ContinuousRep Γ E (Fin (Module.finrank (PadicAlgCl ℓ) V) → E)),
      K ≤ E ∧
        ∀ [TopologicalSpace ((PadicAlgCl ℓ) ⊗[E] (Fin (Module.finrank (PadicAlgCl ℓ) V) → E))]
          [IsModuleTopology (PadicAlgCl ℓ)
            ((PadicAlgCl ℓ) ⊗[E] (Fin (Module.finrank (PadicAlgCl ℓ) V) → E))],
          Nonempty (((ρE.baseChange (PadicAlgCl ℓ)).Iso ρ)) :=
  exists_descent_of_countable (PadicAlgCl.countable_finiteDimensional ℓ)
    (fun E _ ↦ E.toSubmodule.isClosed_of_finiteDimensional) ρ K

end DiagramDescent

section IntegralDescent

/-- **Integral descent over `PadicAlgCl ℓ`.** Every continuous matrix representation
`ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)` of a compact Baire group with separately continuous multiplication
(no continuous inversion is required) is conjugate into `GL ι 𝒪[E]` for a finite extension
`E / ℚ_[ℓ]`: its conjugates have all entries in `E` of norm at most `1`. -/
theorem exists_integral_conj_GL {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] [BaireSpace Γ] (ℓ : ℕ) [Fact ℓ.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)) :
    ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (P : GL ι (PadicAlgCl ℓ)),
      FiniteDimensional ℚ_[ℓ] E ∧ ∀ (g : Γ) (i j : ι),
        (P * ρ g * P⁻¹ : Matrix ι ι (PadicAlgCl ℓ)) i j ∈ E ∧
        ‖(P * ρ g * P⁻¹ : Matrix ι ι (PadicAlgCl ℓ)) i j‖ ≤ 1 := by
  obtain ⟨E, -, hfin, hE⟩ := baire_descent ℓ ρ ⊥
  let ρE : Γ →ₜ* GL ι E := ρ.liftGLOfMem E hE
  -- Equip `E` with its spectral-norm local-field structure, whose topology is the subspace one.
  let : ValuativeRel E := TauCeti.algebraicExtensionValuativeRel ℚ_[ℓ] E
  have : IsNonarchimedeanLocalField E :=
    PadicAlgCl.finiteIntermediateField_isNonarchimedeanLocalField ℓ E
  -- Use `exists_basis_monoidHom_GL` since `Γ` is not assumed to have `ContinuousInv`.
  let σ : ContinuousRep Γ E (ι → E) := ofFramed ρE
  obtain ⟨b, φ, hφ⟩ := σ.exists_basis_monoidHom_GL (Module.finrank_fintype_fun_eq_card E).symm
  let e : Module.Basis ι E (ι → E) := Pi.basisFun E ι
  let PE : GL ι E := (e.toGL (e.equiv b (Equiv.refl _)))⁻¹
  let P : GL ι (PadicAlgCl ℓ) := Matrix.GeneralLinearGroup.map (algebraMap E (PadicAlgCl ℓ)) PE
  refine ⟨E, P, hfin, fun g i j ↦ ?_⟩
  have hσg : ((e.toGL.symm (ρE g) : (ι → E) ≃ₗ[E] (ι → E)) : (ι → E) →ₗ[E] (ι → E)) = σ g := by
    apply (LinearMap.toMatrix e e).injective
    rw [← Module.Basis.coe_toGL, MulEquiv.apply_symm_apply,
      show (σ g : (ι → E) →ₗ[E] (ι → E)) = Matrix.toLin' (ρE g : Matrix ι ι E) from
        ofFramed_apply_eq_toLin' ρE g,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have hconjE : PE * ρE g * PE⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪[E] E) (φ g) := by
    apply Units.ext
    have hb : e.map (e.equiv b (Equiv.refl _)) = b := by
      simp only [Module.Basis.map_equiv, Equiv.refl_symm, Module.Basis.reindex_refl]
    have hgl : PE * ρE g * PE⁻¹ = b.toGL (e.toGL.symm (ρE g)) := by
      calc PE * ρE g * PE⁻¹
          = MulAut.conj (e.toGL (e.equiv b (Equiv.refl _)))⁻¹ (e.toGL (e.toGL.symm (ρE g))) := by
            simp only [PE, MulAut.conj_apply, inv_inv, MulEquiv.apply_symm_apply]
        _ = (e.map (e.equiv b (Equiv.refl _))).toGL (e.toGL.symm (ρE g)) :=
            (e.toGL_map (e.equiv b (Equiv.refl _)) (e.toGL.symm (ρE g))).symm
        _ = b.toGL (e.toGL.symm (ρE g)) := by rw [hb]
    rw [hgl, Module.Basis.coe_toGL, hσg, ← hφ g]
    rfl
  have hPE : (PE * ρE g * PE⁻¹ : Matrix ι ι E) i j ∈ 𝒪[E] := by
    have hmem := SetLike.coe_mem ((φ g : Matrix ι ι 𝒪[E]) i j)
    have hent : (PE * ρE g * PE⁻¹ : Matrix ι ι E) i j =
        algebraMap 𝒪[E] E ((φ g : Matrix ι ι 𝒪[E]) i j) := by
      simpa only [← Units.val_mul, Matrix.GeneralLinearGroup.map_apply] using
        congrArg (fun A : GL ι E ↦ (A : Matrix ι ι E) i j) hconjE
    rw [hent]
    exact hmem
  have hsub : (algebraMap E (PadicAlgCl ℓ) : E →+* PadicAlgCl ℓ) = SubringClass.subtype E :=
    Subfield.algebraMap_ofSubfield (s := E.toSubfield)
  have hconj : P * ρ g * P⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap E (PadicAlgCl ℓ)) (PE * ρE g * PE⁻¹) := by
    simp only [P, map_mul, map_inv, hsub, ContinuousMonoidHom.map_subtype_liftGLOfMem, ρE]
  have hval : (P * ρ g * P⁻¹ : Matrix ι ι (PadicAlgCl ℓ)) i j =
      (((PE * ρE g * PE⁻¹ : GL ι E) : Matrix ι ι E) i j : PadicAlgCl ℓ) := by
    rw [← Units.val_mul, ← Units.val_mul, hconj]
    simp only [Matrix.GeneralLinearGroup.map_apply, IntermediateField.algebraMap_apply]
  rw [hval]
  exact ⟨SetLike.coe_mem _,
    (PadicAlgCl.mem_integerRing_algebraicExtension_iff ℓ E _).mp
      (by simpa only [Units.val_mul] using hPE)⟩

end IntegralDescent

end TauCeti.ContinuousRep
