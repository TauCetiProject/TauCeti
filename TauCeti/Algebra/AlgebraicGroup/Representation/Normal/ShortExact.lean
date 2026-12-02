/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Descent
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Intersection

/-!
# Invariants of the kernel of a short exact sequence

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a field `k`, given on
coordinate Hopf algebras by `p : O(Q) → O(G)` and `i : O(G) → O(N)`
(`TauCeti.CommHopfAlgCat.IsShortExact`). For a representation `M` of `G`, with coaction `ρ`, this
file shows that the vectors fixed by `N`, those with `(id ⊗ i) (ρ m) = m ⊗ 1`, form a
subrepresentation `M^N` of `G` on which `G` acts through `Q`.

Two coassociativity computations show:

* the coaction of an `N`-fixed vector has coefficients in the coinvariants `O(G)^N`, which the
  short exact sequence identifies with `p (O(Q))`
  (`TauCeti.CommHopfAlgCat.IsShortExact.coinvariants_eq_range`);
* a vector whose coaction has coefficients in `p (O(Q))` has its coaction in `M^N ⊗ O(G)`,
  since `i ∘ p` is the trivial homomorphism.

Over a field the two conditions together place `ρ (M^N)` in `M^N ⊗ p (O(Q))`, so `M^N` is a
subcomodule whose coaction descends along the injective coalgebra map `p`
(`CoalgHom.existsUnique_comoduleFactor_iff`).

No smoothness, reducedness or finite type is assumed; in particular `M^N` is built here from the
short exact sequence alone, whereas `TauCeti.HopfIdeal.IsNormal.weightSpaceOneSubcomodule`
constructs the invariants of a normal subgroup for reduced finite-type groups over an
algebraically closed field.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.fixedSubcomodule`: the vectors fixed by `N`, as a
  subrepresentation of `G`.
* `TauCeti.CommHopfAlgCat.IsShortExact.mem_fixedSubcomodule_iff`: membership is the fixed-vector
  condition `(id ⊗ i) (ρ m) = m ⊗ 1`.
* `TauCeti.CommHopfAlgCat.IsShortExact.mem_fixedSubcomodule_iff_mem_corestrict`: these are the
  vectors of `TauCeti.Comodule.fixedSubcomodule` for the coaction corestricted along `i`.
* `TauCeti.CommHopfAlgCat.IsShortExact.existsUnique_comoduleFactor`: the coaction on the vectors
  fixed by `N` descends uniquely along `p` to a representation of `Q`.

## References

* J. S. Milne, *Algebraic Groups* (2017), proof of Corollary 14.7, p. 282.
-/

public section

open scoped TensorProduct

open CategoryTheory

namespace TauCeti

open Comodule

universe u v w

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{v} k}

section Computations

variable (i : G ⟶ N) {M : Type w} [AddCommGroup M] [Module k M] [Comodule k G M]

/-- The defect `m ↦ (id ⊗ i) (ρ m) - m ⊗ 1` of being fixed by the subgroup `i`; its kernel
consists of the vectors fixed by that subgroup. -/
private noncomputable def subgroupFixedDefect : M →ₗ[k] M ⊗[k] N :=
  (i.hom : G →ₗ[k] N).lTensor M ∘ₗ coact (R := k) (C := G) (M := M) -
    (TensorProduct.mk k M N).flip 1

/-- The defect `h ↦ (id ⊗ i) (Δ h) - h ⊗ 1` of being invariant under right translation by the
subgroup `i`. -/
private noncomputable def rightTranslationDefect : G →ₗ[k] G ⊗[k] N :=
  (i.hom : G →ₗ[k] N).lTensor G ∘ₗ Coalgebra.comul - (TensorProduct.mk k G N).flip 1

/-- The defect `h ↦ (i ⊗ id) (Δ h) - 1 ⊗ h` of being invariant under left translation by the
subgroup `i`. -/
private noncomputable def leftTranslationDefect : G →ₗ[k] N ⊗[k] G :=
  (i.hom : G →ₗ[k] N).rTensor G ∘ₗ Coalgebra.comul - TensorProduct.mk k N G 1

/-- Coassociativity relates the two right defects: applying the coefficientwise right defect to
`ρ m` is applying `ρ` to the subgroup defect of `m`. -/
private theorem lTensor_rightTranslationDefect_coact (m : M) :
    (rightTranslationDefect i).lTensor M (coact (R := k) (C := G) m) =
      TensorProduct.assoc k M G N
        ((coact (R := k) (C := G) (M := M)).rTensor N (subgroupFixedDefect i m)) := by
  have hassoc (z : (M ⊗[k] G) ⊗[k] G) :
      TensorProduct.assoc k M G N ((i.hom : G →ₗ[k] N).lTensor (M ⊗[k] G) z) =
        ((i.hom : G →ₗ[k] N).lTensor G).lTensor M (TensorProduct.assoc k M G G z) := by
    rw [LinearMap.lTensor_tensor]
    simp
  have hone (z : M ⊗[k] G) :
      ((TensorProduct.mk k G N).flip 1).lTensor M z =
        TensorProduct.assoc k M G N (z ⊗ₜ[k] (1 : N)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [hx, hy, TensorProduct.add_tmul]
  have hcomm : (coact (R := k) (C := G) (M := M)).rTensor N
      ((i.hom : G →ₗ[k] N).lTensor M (coact (R := k) (C := G) m)) =
        (i.hom : G →ₗ[k] N).lTensor (M ⊗[k] G)
          ((coact (R := k) (C := G) (M := M)).rTensor G (coact (R := k) (C := G) m)) := by
    have h := LinearMap.rTensor_comp_lTensor (f := coact (R := k) (C := G) (M := M))
      (g := (i.hom : G →ₗ[k] N))
    rw [← LinearMap.lTensor_comp_rTensor] at h
    exact LinearMap.congr_fun h _
  simp only [rightTranslationDefect, subgroupFixedDefect, LinearMap.lTensor_sub,
    LinearMap.lTensor_comp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, map_sub, LinearMap.rTensor_tmul, hcomm, hassoc, coassoc_apply, hone]

/-- Coassociativity relates the subgroup defect to the left defect: applying the subgroup defect
coefficientwise to `ρ m` is applying the left defect to the coefficients of `ρ m`. -/
private theorem rTensor_subgroupFixedDefect_coact (m : M) :
    (subgroupFixedDefect i).rTensor G (coact (R := k) (C := G) m) =
      (TensorProduct.assoc k M N G).symm
        ((leftTranslationDefect i).lTensor M (coact (R := k) (C := G) m)) := by
  have hassoc (z : M ⊗[k] (G ⊗[k] G)) :
      ((i.hom : G →ₗ[k] N).lTensor M).rTensor G ((TensorProduct.assoc k M G G).symm z) =
        (TensorProduct.assoc k M N G).symm (((i.hom : G →ₗ[k] N).rTensor G).lTensor M z) :=
    LinearMap.congr_fun
      (LinearMap.rTensor_lTensor_comp_assoc_symm (x := (i.hom : G →ₗ[k] N))) z
  have hone (z : M ⊗[k] G) :
      ((TensorProduct.mk k M N).flip 1).rTensor G z =
        (TensorProduct.assoc k M N G).symm ((TensorProduct.mk k N G 1).lTensor M z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [hx, hy]
  simp only [leftTranslationDefect, subgroupFixedDefect, LinearMap.rTensor_sub,
    LinearMap.rTensor_comp, LinearMap.lTensor_sub, LinearMap.lTensor_comp, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub, ← coassoc_symm_apply, hassoc, hone]

end Computations

namespace CommHopfAlgCat.IsShortExact

variable {p : Q ⟶ G} {i : G ⟶ N}

/-- In a short exact sequence the functions on `G` invariant under right translation by `N` are
exactly those pulled back from `Q`. -/
private theorem ker_rightTranslationDefect (h : IsShortExact p i) :
    LinearMap.ker (rightTranslationDefect i) = LinearMap.range (p.hom : Q →ₗ[k] G) := by
  ext x
  have hcoinv := h.coinvariants_eq_range
  rw [HopfIdeal.kerOfSurjective_eq_ker] at hcoinv
  rw [LinearMap.mem_ker, rightTranslationDefect, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  have hmem := HopfIdeal.mem_coinvariants_ker_iff (h := x) i.hom
  rw [hcoinv] at hmem
  have hmap : Algebra.TensorProduct.map (AlgHom.id k G) (i.hom : G →ₐ[k] N)
      (Coalgebra.comul (R := k) x) =
        (i.hom : G →ₗ[k] N).lTensor G (Coalgebra.comul (R := k) x) := by
    induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
    | tmul a b => simp [Algebra.TensorProduct.map_tmul]
    | add y z hy hz => simp [hy, hz]
  rw [← hmap, ← hmem, LinearMap.mem_range, AlgHom.mem_range]
  simp

/-- The composite of the subgroup inclusion and the quotient map kills the left defect: the
functions pulled back from `Q` are invariant under left translation by `N`. -/
private theorem leftTranslationDefect_comp (h : IsShortExact p i) :
    leftTranslationDefect i ∘ₗ (p.hom : Q →ₗ[k] G) = 0 := by
  have hpi (q : Q) : i.hom (p.hom q) = algebraMap k N (Coalgebra.counit (R := k) q) := by
    have h := congrArg (fun f ↦ f.hom q) h.comp_eq_unit_comp_counit
    simpa using h
  have hmap (z : Q ⊗[k] Q) :
      (i.hom : G →ₗ[k] N).rTensor G
          (TensorProduct.map (p.hom : Q →ₗ[k] G) (p.hom : Q →ₗ[k] G) z) =
        (1 : N) ⊗ₜ[k] p.hom (TensorProduct.lid k Q (Coalgebra.counit.rTensor Q z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, BialgHom.coe_toLinearMap, hpi,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.lid_tmul, map_smul]
    | add y z hy hz => simp [hy, hz, TensorProduct.tmul_add]
  ext q
  simp only [leftTranslationDefect, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.zero_apply, BialgHom.coe_toLinearMap, TensorProduct.mk_apply]
  rw [sub_eq_zero, ← CoalgHomClass.map_comp_comul_apply p.hom, hmap,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k G M]

/-- The coaction of a vector fixed by `N` lies in `M^N ⊗ p (O(Q))`. -/
private theorem coact_mem_range_map_of_mem_ker (h : IsShortExact p i) {m : M}
    (hm : m ∈ LinearMap.ker (subgroupFixedDefect (M := M) i)) :
    coact (R := k) (C := G) m ∈ LinearMap.range (TensorProduct.map
      (LinearMap.ker (subgroupFixedDefect (M := M) i)).subtype (p.hom : Q →ₗ[k] G)) := by
  -- The coefficients of `ρ m` are invariant under right translation by `N`, hence come from `Q`.
  have hA : coact (R := k) (C := G) m ∈
      LinearMap.range ((LinearMap.range (p.hom : Q →ₗ[k] G)).subtype.lTensor M) := by
    rw [← h.ker_rightTranslationDefect,
      ← (Module.Flat.lTensor_exact M (LinearMap.exact_subtype_ker_map _)).linearMap_ker_eq,
      LinearMap.mem_ker, lTensor_rightTranslationDefect_coact, LinearMap.mem_ker.mp hm,
      map_zero, map_zero]
  obtain ⟨y, hy⟩ := TensorProduct.range_map_mono le_rfl (Submodule.range_subtype _).le hA
  -- Coefficients coming from `Q` are invariant under left translation by `N`, so the components
  -- of `ρ m` in `M` are fixed by `N`.
  have hB : coact (R := k) (C := G) m ∈
      LinearMap.range ((LinearMap.ker (subgroupFixedDefect (M := M) i)).subtype.rTensor G) := by
    rw [← (Module.Flat.rTensor_exact G (LinearMap.exact_subtype_ker_map _)).linearMap_ker_eq,
      LinearMap.mem_ker, rTensor_subgroupFixedDefect_coact, ← hy, ← LinearMap.lTensor_def,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h.leftTranslationDefect_comp,
      LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
  refine TensorProduct.range_map_mono le_rfl (Submodule.range_subtype _).le ?_
  rw [Submodule.range_map_subtype_subtype _ _
    (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))]
  exact ⟨hA, hB⟩

variable (M) in
/-- The vectors of a representation `M` of `G` fixed by the kernel `N` of a short exact sequence,
those with `(id ⊗ i) (ρ m) = m ⊗ 1`, form a subrepresentation of `G`.

As a set these are the vectors of `TauCeti.Comodule.fixedSubcomodule` for the coaction of `N`
corestricted along `i`; the content here is that they are stable under the coaction of `G`. -/
noncomputable def fixedSubcomodule (h : IsShortExact p i) : Subcomodule k G M :=
  .ofSubmodule (LinearMap.ker (subgroupFixedDefect (M := M) i)) fun _ hm ↦
    TensorProduct.range_map_mono le_rfl (by simp) (h.coact_mem_range_map_of_mem_ker hm)

/-- A vector lies in `h.fixedSubcomodule M` exactly when it is fixed by `N`. -/
@[simp]
theorem mem_fixedSubcomodule_iff (h : IsShortExact p i) {m : M} :
    m ∈ h.fixedSubcomodule M ↔
      (i.hom : G →ₗ[k] N).lTensor M (coact (R := k) (C := G) m) = m ⊗ₜ[k] (1 : N) := by
  rw [fixedSubcomodule, Subcomodule.mem_ofSubmodule, LinearMap.mem_ker, subgroupFixedDefect,
    LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

/-- The vectors of `h.fixedSubcomodule M` are those of `TauCeti.Comodule.fixedSubcomodule` for
the coaction of `N` corestricted along `i`. -/
theorem mem_fixedSubcomodule_iff_mem_corestrict (h : IsShortExact p i) {m : M} :
    m ∈ h.fixedSubcomodule M ↔
      letI : Comodule k N M := Corestrict (i.hom : G →ₗc[k] N)
      m ∈ Comodule.fixedSubcomodule k N M := by
  let _ : Comodule k N M := Corestrict (i.hom : G →ₗc[k] N)
  rw [h.mem_fixedSubcomodule_iff, Comodule.mem_fixedSubcomodule, Comodule.corestrict_coact_apply,
    ← LinearMap.lTensor_def,
    show (i.hom : G →ₗc[k] N).toLinearMap = i.hom from LinearMap.ext fun _ ↦ by simp]

/-- `G` acts on the vectors fixed by `N` through `Q`: their coaction lands in `M^N ⊗ p (O(Q))`. -/
theorem coact_mem_range_lTensor (h : IsShortExact p i) (x : h.fixedSubcomodule M) :
    coact (R := k) (C := G) x ∈
      LinearMap.range ((p.hom : Q →ₗ[k] G).lTensor (h.fixedSubcomodule M)) := by
  obtain ⟨y, hy⟩ := h.coact_mem_range_map_of_mem_ker x.property
  refine ⟨y, Module.Flat.rTensor_preserves_injective_linearMap (M := G)
    (SMulMemClass.subtype (h.fixedSubcomodule M)) Subtype.val_injective ?_⟩
  rw [Subcomodule.subtype_rTensor_coact, ← hy]
  -- The inclusion of `fixedSubcomodule` is by definition that of the kernel.
  exact LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor
    (f := SMulMemClass.subtype (h.fixedSubcomodule M)) (g := (p.hom : Q →ₗ[k] G))) y

/-- The vectors fixed by `N` form a representation of `Q`: the coaction of
`h.fixedSubcomodule M` descends uniquely along `p`. -/
theorem existsUnique_comoduleFactor (h : IsShortExact p i) :
    ∃! σ : Comodule k Q (h.fixedSubcomodule M),
      (p.hom : Q →ₗc[k] G).toLinearMap.lTensor (h.fixedSubcomodule M) ∘ₗ σ.coact =
        coact (R := k) (C := G) :=
  (CoalgHom.existsUnique_comoduleFactor_iff (p.hom : Q →ₗc[k] G)
    h.faithfullyFlat.injective).mpr h.coact_mem_range_lTensor

end CommHopfAlgCat.IsShortExact

end TauCeti
