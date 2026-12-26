/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine.ExactType
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# The determinant line of a lattice with a Demazure filtration, and its standard sections

Let `x` be a lattice `Λ ⊆ Λ₀` with a Demazure filtration of type `μ` of `Λ₀ ⧸ Λ` for an ideal `I` of
`B` (`TauCeti.ProjectiveLattice.DemazureSublattice`), with chain `Λ₀ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ Λ`. Its
filtration has a determinant line `⨂ i, det (L i ⧸ L (i + 1))`, an invertible `B ⧸ I`-module
(`Ideal.DemazureFiltration.detLine`). This file treats two questions about this line.

* For lattices in `B[1/n]^κ` and `I = (n)`, the line commutes with the base change of `x` along a
  ring map `f : B → B'`
  (`TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv`).
* Let `Λ₀ = B^κ` be the standard lattice, with basis vectors `e j`, and let `a ∈ I`. Choose
  `#{j | i < μ j}` indices `J i k ∈ κ` for every `i` below the largest part of `μ`. The vectors
  `a ^ i • e (J i k)` lie in `L i`, and the tensor product over `i` of the wedges of their classes
  is a *standard section* of the line
  (`TauCeti.ProjectiveLattice.DemazureSublattice.standardWedge`). If `I = (a)`, these sections
  generate the line exactly when the chain is `L i = I ^ i • Λ₀ + Λ`, and if `I` is moreover
  maximal, this holds exactly when one of them is not zero. For lattices in `B[1/n]^κ`, `I = (n)`
  and `a = n`, they commute with base change along `f : B → B'`.

## Main definitions

* `TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv`: base change of
  the determinant line. It is a case of the base change of the determinant line of a filtration
  (`TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv_apply`).
* `TauCeti.ProjectiveLattice.DemazureSublattice.standardWedge`: the standard sections.

## Main results

* `TauCeti.ProjectiveLattice.DemazureSublattice.span_standardWedge_eq_top_iff`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.exists_standardWedge_ne_zero_iff`: when the standard
  sections generate the line.
* `TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv_detLineWedge`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv_standardWedge`:
  wedges, and in particular the standard sections, commute with base change.
* `TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv_self`,
  `TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv_trans`: base
  change of the determinant line along the identity and along composites of ring maps.
* `TauCeti.ProjectiveLattice.DemazureSublattice.exists_one_tmul_standardWedge_ne_zero_iff`: the
  criterion at a point `B → B'` such that `n` generates a maximal ideal of `B'`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open Finset Module TensorProduct

namespace TauCeti.ProjectiveLattice.DemazureSublattice

variable {ι κ : Type*} [Fintype ι] {μ : ι → ℕ} [Finite κ]

/-! ### Standard sections -/

section Standard

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K] {I : Ideal B}
  [DecidableEq κ] (x : DemazureSublattice I μ (standard B K κ)) {a : B}

/-- **The standard sections of the determinant line.** For `a ∈ I` and indices `J i k`, the tensor
product over `i` of the wedges of the classes of the vectors `a ^ i • e (J i k)`, where `e j` are
the standard basis vectors. -/
noncomputable def standardWedge (ha : a ∈ I)
    (J : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → κ) : x.filtration.detLine :=
  x.filtration.adicWedge ha fun i k ↦
    Submodule.Quotient.mk ⟨Pi.single (J i k) 1, single_one_mem_standard (J i k)⟩

/-- `TauCeti.ProjectiveLattice.DemazureSublattice.standardWedge` is
`Ideal.DemazureFiltration.adicWedge` for the classes of the standard basis vectors. -/
theorem standardWedge_def (ha : a ∈ I) (J : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → κ) :
    x.standardWedge ha J = x.filtration.adicWedge ha fun i k ↦
      Submodule.Quotient.mk ⟨Pi.single (J i k) 1, single_one_mem_standard (J i k)⟩ :=
  (rfl)

/-- **The standard sections detect the exact type.** If `I = (a)`, the standard sections generate
the determinant line exactly when the chain is `L i = I ^ i • B^κ + Λ`. -/
theorem span_standardWedge_eq_top_iff (ha : a ∈ I) (hI : I = Ideal.span {a}) :
    Submodule.span (B ⧸ I) (Set.range (x.standardWedge ha)) = ⊤ ↔
      ∀ i, x.step i = I ^ i • (standard B K κ).toSubmodule ⊔ x.lattice.toSubmodule := by
  simp_rw [x.step_eq_pow_smul_sup_iff]
  exact x.filtration.span_adicWedge_eq_top_iff ha hI (span_range_mk_single_eq_top x.lattice)

/-- If `I = (a)` is maximal, some standard section is nonzero exactly when the chain is
`L i = I ^ i • B^κ + Λ`. -/
theorem exists_standardWedge_ne_zero_iff [I.IsMaximal] (ha : a ∈ I) (hI : I = Ideal.span {a}) :
    (∃ J, x.standardWedge ha J ≠ 0) ↔
      ∀ i, x.step i = I ^ i • (standard B K κ).toSubmodule ⊔ x.lattice.toSubmodule := by
  simp_rw [x.step_eq_pow_smul_sup_iff]
  exact x.filtration.exists_adicWedge_ne_zero_iff ha hI
    (span_range_mk_single_eq_top x.lattice)

end Standard

/-! ### Base change -/

section AwayNatCast

variable {B B' : Type*} [CommRing B] [CommRing B'] {n : ℕ}
  [FaithfulSMul B' (Localization.Away (n : B'))]
  {Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (κ → Localization.Away (n : B))}
  {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (κ → Localization.Away (n : B'))}
  (f : B →+* B')

section Lattice

variable (h : Λ₀.awayNatCastBaseChange f = Λ₀')
  (x : DemazureSublattice (Ideal.span {(n : B)}) μ Λ₀)
  {x' : DemazureSublattice (Ideal.span {(n : B')}) μ Λ₀'} (hx : x.awayNatCastBaseChange f h = x')

/-- **The determinant line commutes with base change.** For a lattice `x` with a Demazure filtration
of `Λ₀ ⧸ Λ` for `(n)` and a ring map `f : B → B'`, the determinant line of the base change `x'` of
`x` is the base change along `B ⧸ (n) → B' ⧸ (n)` of the determinant line of `x`. -/
noncomputable def detLineAwayNatCastBaseChangeEquiv :
    letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
    (B' ⧸ Ideal.span {(n : B')}) ⊗[B ⧸ Ideal.span {(n : B)}] x.filtration.detLine
      ≃ₗ[B' ⧸ Ideal.span {(n : B')}] x'.filtration.detLine :=
  letI := f.toAlgebra
  letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
  haveI : IsScalarTower B (B ⧸ Ideal.span {(n : B)}) (B' ⧸ Ideal.span {(n : B')}) :=
    -- By definition of the algebra structures, the structure maps are `f` and `quotientMap _ f _`.
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  Ideal.Filtration.detLineBaseChangeEquiv (x.quotientAwayNatCastBaseChangeEquiv f h hx)
    (fun i _ ↦ x.map_quotientAwayNatCastBaseChangeEquiv_baseChange_N f h hx i)
    fun i _ ↦ x.lTensor_subtype_filtration_N_injective i

/-- `TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv` is
`Ideal.Filtration.detLineBaseChangeEquiv` for the identification of `Λ₀' ⧸ Λ'` with
`B' ⊗[B] (Λ₀ ⧸ Λ)`, so the results on the base change of filtrations apply to it. -/
theorem detLineAwayNatCastBaseChangeEquiv_apply :
    letI := f.toAlgebra
    letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
    haveI : IsScalarTower B (B ⧸ Ideal.span {(n : B)}) (B' ⧸ Ideal.span {(n : B')}) :=
      -- By definition of the algebra structures, the structure maps are `f` and
      -- `quotientMap _ f _`.
      .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
    ∀ y : (B' ⧸ Ideal.span {(n : B')}) ⊗[B ⧸ Ideal.span {(n : B)}] x.filtration.detLine,
      x.detLineAwayNatCastBaseChangeEquiv f h hx y =
        Ideal.Filtration.detLineBaseChangeEquiv (x.quotientAwayNatCastBaseChangeEquiv f h hx)
          (fun i _ ↦ x.map_quotientAwayNatCastBaseChangeEquiv_baseChange_N f h hx i)
          (fun i _ ↦ x.lTensor_subtype_filtration_N_injective i) y :=
  fun _ ↦ (rfl)

/-- **Wedges commute with base change.** The base change of the determinant line sends the tensor
product of the wedges of vectors `y i k` of `Λ₀ ⧸ Λ` to that of the wedges of their base changes. -/
@[simp]
theorem detLineAwayNatCastBaseChangeEquiv_detLineWedge {r : Fin (univ.sup μ) → ℕ}
    (y : ∀ i : Fin (univ.sup μ), Fin (r i) → x.filtration.N i) :
    letI := f.toAlgebra
    letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
    x.detLineAwayNatCastBaseChangeEquiv f h hx (1 ⊗ₜ x.filtration.detLineWedge y) =
      x'.filtration.detLineWedge fun i k ↦
        ⟨x.quotientAwayNatCastBaseChangeEquiv f h hx (1 ⊗ₜ y i k),
          x.map_quotientAwayNatCastBaseChangeEquiv_baseChange_N f h hx i ▸ Submodule.mem_map_of_mem
            (Submodule.tmul_mem_baseChange_of_mem 1 (y i k).property)⟩ :=
  letI := f.toAlgebra
  letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
  haveI : IsScalarTower B (B ⧸ Ideal.span {(n : B)}) (B' ⧸ Ideal.span {(n : B')}) :=
    -- By definition of the algebra structures, the structure maps are `f` and `quotientMap _ f _`.
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  (x.detLineAwayNatCastBaseChangeEquiv_apply f h hx _).trans
    (Ideal.Filtration.detLineBaseChangeEquiv_detLineWedge _ _ _ y)

/-- **Base change of the determinant line along a composite** `B → B' → B''` is the iterated base
change, by `TauCeti.ProjectiveLattice.DemazureSublattice.awayNatCastBaseChange_comp`. -/
theorem detLineAwayNatCastBaseChangeEquiv_trans {B'' : Type*} [CommRing B'']
    [FaithfulSMul B'' (Localization.Away (n : B''))]
    {Λ₀'' : ProjectiveLattice B'' (Localization.Away (n : B''))
      (κ → Localization.Away (n : B''))} (g : B' →+* B'')
    (h' : Λ₀'.awayNatCastBaseChange g = Λ₀'')
    {x'' : DemazureSublattice (Ideal.span {(n : B'')}) μ Λ₀''}
    (hx' : x'.awayNatCastBaseChange g h' = x'') (r : B'' ⧸ Ideal.span {(n : B'')})
    (t : x.filtration.detLine) :
    letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
    letI := (Ideal.quotientMap (Ideal.span {(n : B'')}) g Ideal.span_natCast_le_comap).toAlgebra
    letI := (Ideal.quotientMap (Ideal.span {(n : B'')}) (g.comp f)
      Ideal.span_natCast_le_comap).toAlgebra
    x'.detLineAwayNatCastBaseChangeEquiv g h' hx'
        (r ⊗ₜ x.detLineAwayNatCastBaseChangeEquiv f h hx (1 ⊗ₜ t)) =
      x.detLineAwayNatCastBaseChangeEquiv (g.comp f)
        ((Λ₀.awayNatCastBaseChange_comp f g).trans ((congrArg _ h).trans h'))
        ((x.awayNatCastBaseChange_comp f h g h').trans (hx ▸ hx')) (r ⊗ₜ t) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(n : B'')}) g Ideal.span_natCast_le_comap).toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(n : B'')}) (g.comp f)
    Ideal.span_natCast_le_comap).toAlgebra
  -- By definition of the algebra structures, the structure maps are the given ring maps and the
  -- maps `quotientMap` that they induce.
  have : IsScalarTower B B' B'' := .of_algebraMap_eq' rfl
  have : IsScalarTower B (B ⧸ Ideal.span {(n : B)}) (B' ⧸ Ideal.span {(n : B')}) :=
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  have : IsScalarTower B' (B' ⧸ Ideal.span {(n : B')}) (B'' ⧸ Ideal.span {(n : B'')}) :=
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  have : IsScalarTower B (B ⧸ Ideal.span {(n : B)}) (B'' ⧸ Ideal.span {(n : B'')}) :=
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  rw [detLineAwayNatCastBaseChangeEquiv_apply, detLineAwayNatCastBaseChangeEquiv_apply,
    detLineAwayNatCastBaseChangeEquiv_apply]
  refine Ideal.Filtration.detLineBaseChangeEquiv_trans _ _ _ (fun m ↦ ?_) _ _ _ _ r t
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [quotientAwayNatCastBaseChangeEquiv_tmul_mk, quotientAwayNatCastBaseChangeEquiv_tmul_mk,
    quotientAwayNatCastBaseChangeEquiv_tmul_mk]
  exact congrArg _ (Subtype.ext (funext fun j ↦ by simp [Localization.awayNatCastMap_comp]))

/-- Base change of the determinant line along the identity of `B` is the identity, by
`TauCeti.ProjectiveLattice.DemazureSublattice.awayNatCastBaseChange_id`: it sends `1 ⊗ t` to `t`.
The module structure on `B ⧸ (n)` in the tensor product is the one given by the map that the
identity induces, and is written out because instance search finds the ring itself. -/
theorem detLineAwayNatCastBaseChangeEquiv_self [FaithfulSMul B (Localization.Away (n : B))]
    (t : x.filtration.detLine) :
    letI := (Ideal.quotientMap (Ideal.span {(n : B)}) (.id B) Ideal.span_natCast_le_comap).toAlgebra
    x.detLineAwayNatCastBaseChangeEquiv (.id B) Λ₀.awayNatCastBaseChange_id
      x.awayNatCastBaseChange_id (@tmul _ _ _ _ _ _ Algebra.toModule _ 1 t) = t := by
  let := (Ideal.quotientMap (Ideal.span {(n : B)}) (.id B) Ideal.span_natCast_le_comap).toAlgebra
  let φ := x.detLineAwayNatCastBaseChangeEquiv (.id B) Λ₀.awayNatCastBaseChange_id
    x.awayNatCastBaseChange_id
  have hmap : Function.Surjective (algebraMap (B ⧸ Ideal.span {(n : B)})
      (B ⧸ Ideal.span {(n : B)})) :=
    Ideal.quotientMap_surjective Function.surjective_id
  -- The map `t ↦ φ (1 ⊗ t)` is surjective, and idempotent by base change along `id ∘ id`.
  obtain ⟨u, rfl⟩ := (φ.surjective.comp (TensorProduct.mk_surjective _ _ _ hmap)) t
  exact x.detLineAwayNatCastBaseChangeEquiv_trans (.id B) _ _ (.id B) _ _ 1 u

end Lattice

variable [FaithfulSMul B (Localization.Away (n : B))] [DecidableEq κ]
  (x : DemazureSublattice (Ideal.span {(n : B)}) μ (standard B (Localization.Away (n : B)) κ))
  {x' : DemazureSublattice (Ideal.span {(n : B')}) μ (standard B' (Localization.Away (n : B')) κ)}
  (hx : x.awayNatCastBaseChange f (awayNatCastBaseChange_standard f) = x')

/-- **The standard sections commute with base change.** -/
@[simp]
theorem detLineAwayNatCastBaseChangeEquiv_standardWedge
    (J : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → κ) :
    letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
    x.detLineAwayNatCastBaseChangeEquiv f (awayNatCastBaseChange_standard f) hx
        (1 ⊗ₜ x.standardWedge (Ideal.mem_span_singleton_self _) J) =
      x'.standardWedge (Ideal.mem_span_singleton_self _) J := by
  let := f.toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
  have : IsScalarTower B (B ⧸ Ideal.span {(n : B)}) (B' ⧸ Ideal.span {(n : B')}) :=
    -- By definition of the algebra structures, the structure maps are `f` and `quotientMap _ f _`.
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  have ha : algebraMap B B' n ∈ Ideal.span {(n : B')} :=
    map_natCast (algebraMap B B') n ▸ Ideal.mem_span_singleton_self _
  rw [standardWedge_def, detLineAwayNatCastBaseChangeEquiv_apply,
    Ideal.DemazureFiltration.filtration_detLineBaseChangeEquiv_adicWedge (ha' := ha),
    standardWedge_def]
  have hs (j : κ) : (Localization.awayNatCastMap n f).compLeft κ (Pi.single j 1) =
      Pi.single j 1 :=
    (map_comp_single (Localization.awayNatCastMap n f) j 1).trans (by rw [map_one])
  simp [hs]

/-- **The exact type and the vanishing of the standard sections at a point.** Let `f : B → B'` be a
ring map such that `n` generates a maximal ideal of `B'`. The chain of the base change of `x` along
`f` is `L i = n ^ i • B'^κ + Λ'` exactly when some standard section of the determinant line of `x`
is nonzero in its base change along `B ⧸ (n) → B' ⧸ (n)`. -/
theorem exists_one_tmul_standardWedge_ne_zero_iff [(Ideal.span {(n : B')}).IsMaximal] :
    letI := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
    (∃ J, (1 ⊗ₜ x.standardWedge (Ideal.mem_span_singleton_self _) J :
        (B' ⧸ Ideal.span {(n : B')}) ⊗[B ⧸ Ideal.span {(n : B)}] x.filtration.detLine) ≠ 0) ↔
      ∀ i, (x.awayNatCastBaseChange f (awayNatCastBaseChange_standard f)).step i =
        Ideal.span {(n : B')} ^ i • (standard B' (Localization.Away (n : B')) κ).toSubmodule ⊔
          (x.awayNatCastBaseChange f (awayNatCastBaseChange_standard f)).lattice.toSubmodule := by
  let := (Ideal.quotientMap (Ideal.span {(n : B')}) f Ideal.span_natCast_le_comap).toAlgebra
  rw [← exists_standardWedge_ne_zero_iff _ (Ideal.mem_span_singleton_self _) rfl]
  refine exists_congr fun J ↦ ?_
  rw [← x.detLineAwayNatCastBaseChangeEquiv_standardWedge f rfl, LinearEquiv.map_ne_zero_iff]

end AwayNatCast

end TauCeti.ProjectiveLattice.DemazureSublattice
