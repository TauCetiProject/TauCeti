/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Columns
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.CyclicMatrix
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
import TauCeti.AlgebraicGeometry.SpecialFiber.Flat
import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.Block
import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.Lift
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.Topology.Sober

/-!
# The incidence scheme of a standard lattice chain is universally generalizing

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing. For a
quotient rank `q`, the incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π q a`
classifies the families `F_i ⊆ A^h`, `i ∈ ℤ/r`, of kernels of quotients of rank `q` that are
compatible with the transitions of the standard periodic lattice chain `a`. This file proves that
all its base changes are generalizing over the base, for every `q`, `O` and `π`. Consequently, over
a domain every point is a specialization of a point of the generic fibre. Over a discrete
valuation ring this is the topological half of the flatness of the local model of `GL_h`: a locally
Noetherian scheme with reduced special fibre is flat when its generic fibre is dense. So the scheme
is flat over a discrete valuation ring if its special fibre is reduced; this file does not prove
that it is.

## The proof

A point of the scheme over a field `k` is given by surjections `U_i : k^h → k^q`, and compatibility
with the `i`th transition says that `U_i D_i = C_i U_{i+1}` for a square matrix `C_i`, where `D_i`
is the diagonal matrix of the transition, with entries `1` and `π`. As the `D_i` multiply to `π` and
the `U_i` are surjective, each composite of the `C_i` once around the cycle is multiplication by
`π`. So the `C_i` are the blocks of a cyclic matrix of degree one over `ℤ/r` whose `r`th power is
`π`, and by `Matrix.exists_isLocalRing_map_eq_of_pow_eq_smul_one` they lift to matrices `C_i'` with
the same property over a local domain `R`, with any prescribed kernel in the base below the given
point.

It remains to lift the `U_i`. Let `s(j)` be the unique step that rescales the basis vector `e_j`.
Away from `s(j)` the transitions fix `e_j`, so the equations determine the `j`th columns of all the
`U_i` from that of `U_{s(j)}`: it is `C_i C_{i+1} ⋯ C_{s(j)-1}` applied to the latter. Any lift of
this one column therefore extends to a solution over `R`, where the equation at the step `s(j)`
holds because the composite of the `C_i'` around the cycle is `π`. The lifted matrices are
surjective since `R` is local. The columns determined in this way are
`TauCeti.AlgebraicGeometry.standardChainColumn`.

The argument does not use the decomposition of the special fibre into Schubert varieties.

## Main results

* `TauCeti.AlgebraicGeometry.universally_generalizingMap_standardChainScheme_hom`: every base change
  of the incidence scheme is generalizing.
* `TauCeti.AlgebraicGeometry.dense_preimage_genericPoint_standardChainScheme`: its generic fibre
  over a domain is dense.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_isReduced_specialFiber`: it is flat
  over a discrete valuation ring if its special fibre is reduced.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the incidence scheme, its flatness, and the reduction of flatness to
  reducedness of the special fibre and lifting of its generic points.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Matrix

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ}

/-! ### Lifting points over fields -/

section Lift

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h}

/-- **Lifting columns.** Columns over a field `k` that satisfy the equations of the chain lift to
columns over a local domain with the prescribed kernel `𝔮`. -/
private theorem exists_lift_columns (ha : StrictMono a) {A k : Type u} [CommRing A] [Field k]
    [Algebra O A] [Algebra A k] [Algebra O k] [IsScalarTower O A k] {𝔮 : Ideal A} [𝔮.IsPrime]
    (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    {U : Fin r → Fin h → Fin q → k} (hU : ∀ i, Submodule.span k (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) k, ∀ j,
      algebraMap O k (standardChainDiag π a i j) • U i j = C *ᵥ U (finRotate r i) j) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (_ : Algebra O R) (_ : IsScalarTower O A R) (f : R →ₐ[A] k)
      (V : Fin r → Fin h → Fin q → R), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ (∀ i j x, f (V i j x) = U i j x) ∧
      ∀ i, ∃ C : Matrix (Fin q) (Fin q) R, ∀ j,
        algebraMap O R (standardChainDiag π a i j) • V i j = C *ᵥ V (finRotate r i) j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- for the empty chain there are no equations, and any local domain with the given kernel works
    obtain ⟨R, _, _, _, _, f, hf, hker⟩ := Ideal.exists_isLocalRing_ker_algebraMap_eq h𝔮
    let : Algebra O R := ((algebraMap A R).comp (algebraMap O A)).toAlgebra
    exact ⟨R, _, inferInstance, inferInstance, _, _, .of_algebraMap_eq' rfl, f, nofun,
      hf, hker, nofun, nofun⟩
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨s, hs⟩ := exists_forall_mem_standardChainStep_iff_eq ha
  choose C hC using hc
  obtain ⟨R, _, _, _, _, f, T, hf, hker, hT, hTr, hfT⟩ :=
    exists_isLocalRing_map_eq_of_pow_eq_smul_one (π := algebraMap O A π) h𝔮
      card_cyclicBlockDegree_eq (cyclicBlockMatrix_mem_weightSubmodule C) (by
        rw [← IsScalarTower.algebraMap_apply]
        exact cyclicBlockMatrix_pow_eq_smul_one_of_span_eq_top π hs hC hU)
  let : Algebra O R := ((algebraMap A R).comp (algebraMap O A)).toAlgebra
  have : IsScalarTower O A R := .of_algebraMap_eq' rfl
  rw [← IsScalarTower.algebraMap_apply] at hTr
  -- lift the columns at the steps that rescale them, and transport them by the powers of `T`
  let y (j : Fin h) (p : Fin r × Fin q) : R := Function.surjInv hf (U p.1 j p.2)
  refine ⟨R, _, inferInstance, inferInstance, _, _, inferInstance, f, standardChainColumn T s y,
    hf, hker, fun i j x ↦ ?_, fun i ↦
      ⟨_, standardChainDiag_smul_standardChainColumn π hs hT hTr y i⟩⟩
  have hy : (fun j ↦ f ∘ y j) = fun j p ↦ U p.1 j p.2 :=
    funext₂ fun j p ↦ Function.surjInv_eq hf _
  rw [← standardChainColumn_cyclicBlockMatrix π hs hC i j, ← hfT, ← hy]
  exact congr_fun (comp_standardChainColumn (f : R →+* k) T s y i j) x

end Lift

/-! ### The incidence scheme is universally generalizing -/

section Main

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h}

/-- Every point of the incidence scheme over a field `k` lifts to a point over a domain. For an
`O`-algebra `A` that maps to `k` and a prime `𝔮` of `A` below the kernel of this map, the domain can
be chosen to be an `A`-algebra with kernel `𝔮`. -/
private theorem exists_lift (ha : StrictMono a) {A k : Type u} [CommRing A] [Field k]
    [Algebra O A] [Algebra A k] [Algebra O k] [IsScalarTower O A k] {𝔮 : Ideal A} [𝔮.IsPrime]
    (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O k))) ⟶ standardChainScheme O π q a) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra A R) (_ : Algebra O R)
      (_ : IsScalarTower O A R) (f : R →ₐ[A] k)
      (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O R))) ⟶
        standardChainScheme O π q a), RingHom.ker (algebraMap A R) = 𝔮 ∧
        Spec.map (CommRingCat.ofHom (f : R →+* k)) ≫ p.left = g.left := by
  obtain ⟨U, hU, hc, rfl⟩ := exists_standardChainSchemeHomOfColumns_eq π g
  obtain ⟨R, _, _, _, _, _, _, f, V, hf, hker, hfV, hV⟩ := exists_lift_columns π ha h𝔮 hU hc
  have : IsLocalHom (f : R →+* k) := .of_surjective _ hf
  have hspan (i : Fin r) : Submodule.span R (Set.range (V i)) = ⊤ :=
    RingHom.span_range_eq_top_of_span_range_comp_eq_top (f : R →+* k) hf <| by
      rw [← hU i]
      congr 2
      ext j x
      exact hfV i j x
  exact ⟨R, _, inferInstance, _, _, inferInstance, f, standardChainSchemeHomOfColumns π V hspan hV,
    hker, SpecMap_comp_standardChainSchemeHomOfColumns_left π (f.restrictScalars O) hfV⟩

/-- **The incidence scheme is universally generalizing.** For a strictly increasing lattice chain
and every quotient rank, all base changes of the incidence scheme are generalizing over the base,
as they would be if it were flat. There is no hypothesis on `O` or `π`.

The chain has to be strictly increasing. For `h = 2`, `q = 1` and the constant family `a` on two
indices, both transitions are multiplication by `π`; over a discrete valuation ring with uniformizer
`π` the generic fibre is then the diagonal `ℙ¹` and the special fibre is `ℙ¹ × ℙ¹`, whose generic
point does not lift. -/
theorem universally_generalizingMap_standardChainScheme_hom (ha : StrictMono a) :
    (topologically GeneralizingMap).universally (standardChainScheme O π q a).hom :=
  Scheme.Hom.universally_generalizingMap_of_forall_exists_algHom_lift
    fun _ _ h𝔮 g ↦ exists_lift π ha h𝔮 g

/-- The incidence scheme of a strictly increasing lattice chain is generalizing over the base. -/
theorem generalizingMap_standardChainScheme_hom (ha : StrictMono a) :
    GeneralizingMap (standardChainScheme O π q a).hom :=
  universally_generalizingMap_standardChainScheme_hom π ha _ _ _ IsPullback.of_id_snd

/-- **The generic fibre is dense.** Over a domain, the generic fibre of the incidence scheme of a
strictly increasing lattice chain is dense. -/
theorem dense_preimage_genericPoint_standardChainScheme [IsDomain O] (ha : StrictMono a) :
    Dense ((standardChainScheme O π q a).hom ⁻¹' {genericPoint (Spec (.of O))}) :=
  (generalizingMap_standardChainScheme_hom π ha).dense_preimage_genericPoint

/-- **Flatness from the special fibre.** Over a discrete valuation ring, the incidence scheme of a
strictly increasing lattice chain is flat if its special fibre is reduced. -/
theorem flat_standardChainScheme_hom_of_isReduced_specialFiber [IsDomain O]
    [IsDiscreteValuationRing O] (ha : StrictMono a)
    [IsReduced (specialFiber O (standardChainScheme O π q a).hom).left] :
    Flat (standardChainScheme O π q a).hom := by
  have : IsLocallyNoetherian (standardChainScheme O π q a).left :=
    LocallyOfFiniteType.isLocallyNoetherian (standardChainScheme O π q a).hom
  exact (Scheme.Hom.flat_iff_generalizingMap _).2 (generalizingMap_standardChainScheme_hom π ha)

end Main

end TauCeti.AlgebraicGeometry
