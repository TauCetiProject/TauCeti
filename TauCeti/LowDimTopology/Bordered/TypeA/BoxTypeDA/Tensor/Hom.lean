/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.Restrict
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Hom
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.Basic
import TauCeti.LowDimTopology.Bordered.TypeA.Invariance

/-!
# Homotopy invariance of `M ⊠_I P` in the type `A` module

Let `P = ^B P_A` be a type `DA` bimodule (`TauCeti.TypeDAStructure`) with generators `Y`, over a
ring of characteristic two, and let the idempotents `ιB s` of `B` be cycles. For a strictly unital
type `A` module `M` over `B`, the box tensor product of bordered Floer theory is the submodule
`M ⊠_I P` of the row vectors over the idempotents
(`TauCeti.TypeDAStructure.typeABoxTensorModule`), cut out of the module `M ⊠ P` on all row vectors
`Y → M`. This file restricts the functoriality of `M ⊠ P` in `M`
(`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Hom`) to it. As there, either `P` is left bounded
and nothing is asked of the modules, morphisms and homotopies, or all of these are bounded.

* **Morphisms.** A row vector of the mapping cone of a strictly unital morphism `f` from `M` to `M'`
  lies over the idempotents exactly when its two components do
  (`TauCeti.TypeDAStructure.mem_typeABoxTensor_cone_iff`), and the operations of the box tensor
  product with the cone preserve such row vectors. So the components of `f ⊠ P`, which are
  off-diagonal components of these operations, send `M ⊠_I P` into `M' ⊠_I P`
  (`TauCeti.TypeDAStructure.typeABoxMapOfHom_mem_typeABoxTensor`), and `f ⊠ P` restricts to a
  morphism `f ⊠_I P` (`TauCeti.TypeDAStructure.typeABoxTensorHom`), compatibly with identities, sums
  and composites.
* **Homotopies.** The components of `H ⊠ P`, for a strictly unital homotopy `H`, are among those of
  the morphism induced by the strictly unital morphism `(id, H)` into a mapping cone, so `H ⊠ P`
  restricts too (`TauCeti.TypeDAStructure.typeABoxTensorHomotopy`). Hence a homotopy equivalence of
  type `A` modules by strictly unital morphisms and homotopies induces a homotopy equivalence
  `M ⊠_I P ≃ M' ⊠_I P` (`TauCeti.TypeDAStructure.typeABoxTensorHomotopyId`).
* **Strict units.** When `P` is strictly unital for the idempotents of `A`, so are the morphisms
  `f ⊠_I P` (`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorHom`) and the homotopies
  `H ⊠_I P` (`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorHomotopy`), so that these
  constructions can be applied again to `M ⊠_I P` and a bimodule over `A`.

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxTensorHom`: the morphism `f ⊠_I P` from `M ⊠_I P` to `M' ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxTensorHomotopy`: the homotopy `H ⊠_I P` between `f ⊠_I P` and
  `g ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxTensorHomotopyId`: the homotopy between
  `(g ⊠_I P) ∘ (f ⊠_I P)` and the identity induced by a homotopy between `g ∘ f` and the identity.

## Main results

* `TauCeti.TypeDAStructure.typeABoxMapOfHom_mem_typeABoxTensor`: the components of `f ⊠ P` preserve
  the box tensor products over the idempotents.
* `TauCeti.TypeDAStructure.typeABoxTensorHom_id`, `TauCeti.TypeDAStructure.typeABoxTensorHom_add`
  and `TauCeti.TypeDAStructure.typeABoxTensorHom_comp`: functoriality of `M ⊠_I P` in `M`.
* `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorHom`,
  `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorHomotopy` and
  `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorHomotopyId`: strict unitality.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules, their functoriality and
  homotopy invariance).
-/

public section

namespace TauCeti

open UngradedAInfinityRightModuleHom

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y) {M M' M'' : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Mm : UngradedAInfinityRightModule dB M} {Mm' : UngradedAInfinityRightModule dB M'}
  {Mm'' : UngradedAInfinityRightModule dB M''}

/-! ### The components on row vectors over the idempotents -/

variable {P} in
/-- **Row vectors of a mapping cone over the idempotents.** For a strictly unital morphism `f`, a
row vector of the mapping cone of `f` lies in the box tensor product over the idempotents exactly
when its first and second components do: the cone acts by
`(m, m') ↦ (m₂(m, ιB s), m'₂(m', ιB s) + f₂(m, ιB s))`, and `f₂(·, ιB s) = 0`. -/
theorem mem_typeABoxTensor_cone_iff {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB) {ψ : Y → M × M'} :
    ψ ∈ P.typeABoxTensor f.cone ↔
      (fun y => (ψ y).1) ∈ P.typeABoxTensor Mm ∧ (fun y => (ψ y).2) ∈ P.typeABoxTensor Mm' := by
  simpa only [mem_typeABoxTensor_iff, TypeDStructure.mem_typeABoxTensor_iff, toTypeD_idem] using
    hfu.mem_typeABoxTensor_cone_iff (N := P.toTypeD) (ψ := ψ)

variable [DecidableEq Y] [CharP R 2] {P}

/-- **The components of `f ⊠ P` preserve the box tensor products over the idempotents**, for a
strictly unital morphism `f` of strictly unital modules, over idempotents that are cycles. -/
theorem typeABoxMapOfHom_mem_typeABoxTensor (hMu : Mm.IsStrictlyUnital ιB)
    (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hfu : f.IsStrictlyUnital ιB)
    (hC : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.act k = 0) (n : ℕ) (a : Fin n → A)
    {ψ : Y → M} (hψ : ψ ∈ P.typeABoxTensor Mm) :
    P.typeABoxMapOfHom f n a ψ ∈ P.typeABoxTensor Mm' := by
  have hψ' : (fun y => (ψ y, (0 : M'))) ∈ P.typeABoxTensor f.cone :=
    (mem_typeABoxTensor_cone_iff hfu).2 ⟨hψ, zero_mem (P.typeABoxTensor Mm')⟩
  simpa only [← typeABoxMapOfHom_apply] using ((mem_typeABoxTensor_cone_iff hfu).1
    (typeABoxAct_mem_typeABoxTensor (hfu.cone hMu hMu') hdι hC n a hψ')).2

/-! ### The morphism `f ⊠_I P` -/

variable (P) in
/-- **The morphism `f ⊠_I P` of box tensor products over the idempotents** induced by a strictly
unital morphism `f` of strictly unital type `A` modules from `M` to `M'`, over idempotents that are
cycles, when `P` is left bounded or the operations of `M` and `M'` and the components of `f` vanish
from some arity on: the restriction of `f ⊠ P` (`TauCeti.TypeDAStructure.typeABoxHom`). -/
noncomputable def typeABoxTensorHom (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    UngradedAInfinityRightModuleHom (P.typeABoxTensorModule hMu hdι hM)
      (P.typeABoxTensorModule hMu' hdι hM') :=
  (P.typeABoxHom f hM hM' hf).restrict
    (fun n a ψ => by rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act])
    (fun n a ψ => by rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act])
    fun n a _ hψ => by
      rw [typeABoxHom_map]
      exact typeABoxMapOfHom_mem_typeABoxTensor hMu hMu' hdι hfu
        (isLeftBounded_or_exists_cone_act_eq_zero hM hM' hf) n a hψ

/-- The components of `f ⊠_I P` are those of `f ⊠ P`. -/
@[simp]
theorem coe_typeABoxTensorHom_map_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : P.typeABoxTensor Mm) :
    ((P.typeABoxTensorHom f hMu hMu' hdι hfu hM hM' hf).map n a ψ : Y → M') =
      P.typeABoxMapOfHom f n a ψ := by
  rw [typeABoxTensorHom, coe_restrict_map_apply, typeABoxHom_map]

/-- **The identity morphism induces the identity morphism** of `M ⊠_I P`. -/
@[simp]
theorem typeABoxTensorHom_id (hMu : Mm.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hid' : (UngradedAInfinityRightModuleHom.id Mm).IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hid : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (UngradedAInfinityRightModuleHom.id Mm).map k = 0) :
    P.typeABoxTensorHom (UngradedAInfinityRightModuleHom.id Mm) hMu hMu hdι hid' hM hM hid =
      UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hdι hM) := by
  simp only [typeABoxTensorHom, typeABoxHom_id, restrict_id]

/-- **Sums of morphisms induce sums of morphisms** of box tensor products over the idempotents. -/
theorem typeABoxTensorHom_add (f g : UngradedAInfinityRightModuleHom Mm Mm')
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hfg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g).map k = 0) :
    P.typeABoxTensorHom (f + g) hMu hMu' hdι (hfu.add hgu) hM hM' hfg =
      P.typeABoxTensorHom f hMu hMu' hdι hfu hM hM' hf +
        P.typeABoxTensorHom g hMu hMu' hdι hgu hM hM' hg := by
  ext n a ψ : 4
  refine Subtype.ext ?_
  simp [P.typeABoxMapOfHom_add f g hM hM' hf hg n]

/-- **Composites induce composites** of morphisms of box tensor products over the idempotents. -/
theorem typeABoxTensorHom_comp (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') (hMu : Mm.IsStrictlyUnital ιB)
    (hMu' : Mm'.IsStrictlyUnital ιB) (hMu'' : Mm''.IsStrictlyUnital ιB)
    (hdι : ∀ s, dB (ιB s) = 0) (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hM'' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm''.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hgf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (g.comp f).map k = 0) :
    P.typeABoxTensorHom (g.comp f) hMu hMu'' hdι (hgu.comp hfu) hM hM'' hgf =
      (P.typeABoxTensorHom g hMu' hMu'' hdι hgu hM' hM'' hg).comp
        (P.typeABoxTensorHom f hMu hMu' hdι hfu hM hM' hf) := by
  simp only [typeABoxTensorHom, P.typeABoxHom_comp g f hM hM' hM'' hf hg hgf]
  exact restrict_comp ..

/-- **The morphism `f ⊠_I P` is strictly unital** for the idempotents of `A` when `P` is. -/
theorem isStrictlyUnital_typeABoxTensorHom {T : Type*} [DecidableEq T] {ιA : T → A}
    {idemA : Y → T} (hPu : P.IsStrictlyUnital ιA idemA)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hMu : Mm.IsStrictlyUnital ιB)
    (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0) (hfu : f.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    (P.typeABoxTensorHom f hMu hMu' hdι hfu hM hM' hf).IsStrictlyUnital ιA :=
  (P.isStrictlyUnital_typeABoxHom hMu hMu' hfu hPu hM hM' hf).restrict _ _ _

/-! ### The homotopy `H ⊠_I P` -/

/-- The components of `H ⊠ P` preserve the box tensor products over the idempotents, for a strictly
unital homotopy `H`: they are the second components of the map induced by the strictly unital
morphism `(id, H)` into the mapping cone of `f + g`. -/
theorem typeABoxHomotopy_map_mem_typeABoxTensor {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f g} (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB)
    (hdι : ∀ s, dB (ιB s) = 0) (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB)
    (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0)
    (n : ℕ) (a : Fin n → A) {ψ : Y → M} (hψ : ψ ∈ P.typeABoxTensor Mm) :
    (P.typeABoxHomotopy H hM hM' hf hg hH).map n a ψ ∈ P.typeABoxTensor Mm' := by
  have h := ((mem_typeABoxTensor_cone_iff (hfu.add hgu)).1 (typeABoxMapOfHom_mem_typeABoxTensor hMu
    ((hfu.add hgu).cone hMu hMu') hdι hHu.toConeHom
      (isLeftBounded_or_exists_toConeHom_cone_act_eq_zero hM hM' hf hg hH) n a hψ)).2
  simpa only [← typeABoxHomotopy_map_apply P H hM hM' hf hg hH] using h

variable (P) in
/-- **Homotopies induce homotopies over the idempotents**: a strictly unital homotopy `H` between
strictly unital morphisms `f` and `g` induces a homotopy `H ⊠_I P` between `f ⊠_I P` and
`g ⊠_I P`, the restriction of `H ⊠ P` (`TauCeti.TypeDAStructure.typeABoxHomotopy`). -/
noncomputable def typeABoxTensorHomotopy {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB)
    (hdι : ∀ s, dB (ιB s) = 0) (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB)
    (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    Homotopy (P.typeABoxTensorHom f hMu hMu' hdι hfu hM hM' hf)
      (P.typeABoxTensorHom g hMu hMu' hdι hgu hM hM' hg) :=
  (P.typeABoxHomotopy H hM hM' hf hg hH).restrict _ _ _ _ fun n a _ hψ =>
    typeABoxHomotopy_map_mem_typeABoxTensor hMu hMu' hdι hfu hgu hHu hM hM' hf hg hH n a hψ

/-- The components of `H ⊠_I P` are those of `H ⊠ P`. -/
@[simp]
theorem coe_typeABoxTensorHomotopy_map_apply {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB)
    (hdι : ∀ s, dB (ιB s) = 0) (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB)
    (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : P.typeABoxTensor Mm) :
    ((P.typeABoxTensorHomotopy H hMu hMu' hdι hfu hgu hHu hM hM' hf hg hH).map n a ψ : Y → M') =
      (P.typeABoxHomotopy H hM hM' hf hg hH).map n a ψ := by
  rw [typeABoxTensorHomotopy, Homotopy.coe_restrict_map_apply]

/-- **The homotopy `H ⊠_I P` is strictly unital** for the idempotents of `A` when `P` is. -/
theorem isStrictlyUnital_typeABoxTensorHomotopy {T : Type*} [DecidableEq T] {ιA : T → A}
    {idemA : Y → T} (hPu : P.IsStrictlyUnital ιA idemA)
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g}
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB) (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    (P.typeABoxTensorHomotopy H hMu hMu' hdι hfu hgu hHu hM hM' hf hg hH).IsStrictlyUnital ιA :=
  (P.isStrictlyUnital_typeABoxHomotopy hMu hMu' hfu hgu hHu hPu hM hM' hf hg hH).restrict
    _ _ _ _ _

variable (P) in
/-- **Homotopy invariance of `M ⊠_I P` in the type `A` module.** Let `f` from `M` to `M'` and `g`
from `M'` to `M` be strictly unital morphisms and `H` a strictly unital homotopy between `g ∘ f` and
the identity of `M`. If `P` is left bounded, or the modules, morphisms and homotopy are bounded,
then `(g ⊠_I P) ∘ (f ⊠_I P)` is homotopic to the identity of `M ⊠_I P`, through `H ⊠_I P`. With the
same statement for `f ∘ g`, a homotopy equivalence of type `A` modules induces a homotopy
equivalence `M ⊠_I P ≃ M' ⊠_I P` of type `A` modules over `A`. -/
noncomputable def typeABoxTensorHomotopyId (f : UngradedAInfinityRightModuleHom Mm Mm')
    (g : UngradedAInfinityRightModuleHom Mm' Mm)
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm))
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB) (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    Homotopy ((P.typeABoxTensorHom g hMu' hMu hdι hgu hM' hM hg).comp
        (P.typeABoxTensorHom f hMu hMu' hdι hfu hM hM' hf))
      (UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hdι hM)) :=
  have hgf := isLeftBounded_or_exists_comp_map_eq_zero hf hg
  have hid := .inr (exists_forall_ge_id_map_eq_zero (Mm := Mm))
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (typeABoxTensorHom_comp g f hMu hMu' hMu hdι hfu hgu hM hM' hM hf hg hgf).symm).trans
    ((P.typeABoxTensorHomotopy H hMu hMu hdι (hgu.comp hfu) isStrictlyUnital_id hHu hM hM hgf hid
      hH).trans (UngradedAInfinityRightModuleHom.Homotopy.ofEq
        (typeABoxTensorHom_id hMu hdι isStrictlyUnital_id hM hid)))

/-- The components of the homotopy between `(g ⊠_I P) ∘ (f ⊠_I P)` and the identity are those of
`H ⊠_I P`. -/
@[simp]
theorem typeABoxTensorHomotopyId_map (f : UngradedAInfinityRightModuleHom Mm Mm')
    (g : UngradedAInfinityRightModuleHom Mm' Mm)
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm))
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB) (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) (n : ℕ) :
    (P.typeABoxTensorHomotopyId f g H hMu hMu' hdι hfu hgu hHu hM hM' hf hg hH).map n =
      (P.typeABoxTensorHomotopy H hMu hMu hdι (hgu.comp hfu) isStrictlyUnital_id hHu hM hM
        (isLeftBounded_or_exists_comp_map_eq_zero hf hg) (.inr exists_forall_ge_id_map_eq_zero)
        hH).map n := by
  simp [typeABoxTensorHomotopyId]

/-- The homotopy between `(g ⊠_I P) ∘ (f ⊠_I P)` and the identity is strictly unital for the
idempotents of `A` when `P` is. -/
theorem isStrictlyUnital_typeABoxTensorHomotopyId {T : Type*} [DecidableEq T] {ιA : T → A}
    {idemA : Y → T} (hPu : P.IsStrictlyUnital ιA idemA)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    {H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)}
    (hMu : Mm.IsStrictlyUnital ιB) (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)
    (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB) (hHu : H.IsStrictlyUnital ιB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    (P.typeABoxTensorHomotopyId f g H hMu hMu' hdι hfu hgu hHu hM hM' hf hg hH).IsStrictlyUnital
      ιA :=
  Homotopy.isStrictlyUnital_iff.mpr fun _ _ _ _ hi => by
    rw [typeABoxTensorHomotopyId_map]
    exact (isStrictlyUnital_typeABoxTensorHomotopy hPu hMu hMu hdι (hgu.comp hfu)
      isStrictlyUnital_id hHu hM hM _ _ hH).map_eq_zero hi

end TypeDAStructure

end TauCeti
