/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Finite free models from finitely generated cohomology of mapping cones

Let `A` be a ring and `M` a cochain complex of `A`-modules. Call a *finite free model* of `M` a
quasi-isomorphism `P ⟶ M` from a bounded above complex `P` of finitely generated free modules.

* `CochainComplex.exists_quasiIso_finite_free_of_finite_homology_mappingCone`: if the cohomology of
  `M` vanishes above `b` and, for every map `φ : P ⟶ M` from a complex of finite free modules
  vanishing above `b` whose mapping cone is exact in degrees `≥ n + 1`, the cohomology of the
  mapping cone in degree `n` is finitely generated, then `M` has a finite free model vanishing
  above `b`.

This criterion is used in
`TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution.LocalizationSpan` to show that finite
free models can be found Zariski locally.

## Construction

The model is built from the top degree down, one degree at a time, as in the Noetherian case
`CochainComplex.exists_quasiIso_finite_free`; here each step needs the finite generation of one
cohomology module of a mapping cone instead of that of the cohomology of `M`. Suppose
`φ : P ⟶ M` is a map from a complex of finite free modules vanishing above `b` which induces
isomorphisms on cohomology above `n + 1` and a surjection in degree `n + 1`, so that the mapping
cone `C` of `φ` is exact in every degree `≥ n + 1`, and `Hⁿ(C)` is finitely generated.

Finitely many cycles `cⱼ = (xⱼ, yⱼ) ∈ P^{n+1} ⊕ Mⁿ` of `C` whose classes generate `Hⁿ(C)` define
a chain map `v` from the free module `F` on them, placed in degree `n + 1`, to `P`, together with
a null homotopy of `v ≫ φ`. The mapping cone of `v` is `P` with `F` added in degree `n`, and the
induced map to `M` is an isomorphism on cohomology above `n` and a surjection in degree `n`.

The models of all stages form a sequence of inclusions which is constant in each fixed degree
from some stage on; its colimit is the finite free model of `M`. This colimit step dualises Joël
Riou's Mathlib argument for limits of eventually constant towers of complexes,
`HomologicalComplex.isIso_π_f_of_isLimit_of_isEventuallyConstantTo` and
`HomologicalComplex.quasiIsoAt_π_of_isLimit_of_isEventuallyConstantTo`
(`Mathlib.Algebra.Homology.HomologicalComplexLimitsEventuallyConstant`), which serve the sequential
construction of `Mathlib.Algebra.Homology.Factorizations.CM5a`.

## References

* [Stacks Project, Tag 066D](https://stacks.math.columbia.edu/tag/066D), whose proof uses this
  construction.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe u

namespace CochainComplex

namespace MappingConeResolution

open HomComplex mappingCone ZeroObject

section Construction

variable {A : Type u} [Ring A] (M : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ)

/-- A finite free model of `M` constructed down to degree `n`: a complex `P` of finitely generated
free modules vanishing above `b`, with a chain map `φ : P ⟶ M` inducing isomorphisms on
cohomology above `n` and a surjection in degree `n`. -/
private structure Stage (n : ℤ) where
  /-- The complex of finite free modules. -/
  P : CochainComplex (ModuleCat.{u} A) ℤ
  /-- The comparison map to `M`. -/
  φ : P ⟶ M
  le : n ≤ b + 1
  isZero : ∀ i, b < i → IsZero (P.X i)
  free : ∀ i, Module.Free A (P.X i)
  finite : ∀ i, Module.Finite A (P.X i)
  quasiIsoAt : ∀ i, n < i → QuasiIsoAt φ i
  epi : Epi (homologyMap φ n)

variable {M b}

/-- A stage down to degree `n` is a stage down to any degree `n'` equal to `n`. -/
private def Stage.ofEq {n n' : ℤ} (S : Stage M b n) (h : n = n') : Stage M b n' where
  P := S.P
  φ := S.φ
  le := h ▸ S.le
  isZero := S.isZero
  free := S.free
  finite := S.finite
  quasiIsoAt i hi := S.quasiIsoAt i (h ▸ hi)
  epi := h ▸ S.epi

/-- Finitely many cycles of degree `i` of a complex such that every cycle of degree `i` is a
linear combination of them up to a boundary. -/
private structure Gens (C : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) where
  /-- The number of cycles. -/
  m : ℕ
  /-- The cycles. -/
  c : Fin m → C.X i
  d_c : ∀ j, C.d i (i + 1) (c j) = 0
  span : ∀ x : C.X i, C.d i (i + 1) x = 0 →
    ∃ (r : Fin m → A) (y : C.X (i - 1)), ∑ j, r j • c j + C.d (i - 1) i y = x

/-- When the cohomology in degree `i` is finitely generated, there are such cycles. -/
private lemma Gens.nonempty {C : CochainComplex (ModuleCat.{u} A) ℤ} {i : ℤ}
    (h : Module.Finite A (C.homology i)) : Nonempty (Gens C i) := by
  obtain ⟨m, c, hc, hspan⟩ := C.exists_fin_moduleCat_cycles_generating h (p := i - 1) (by simp)
  exact ⟨⟨m, c, fun j ↦ hc j _, fun x hx ↦
    hspan x (C.d_apply_eq_zero_of_d_next_apply_eq_zero (by simp) hx)⟩⟩

namespace Stage

variable {n : ℤ}

/-- The free module on the chosen generators. -/
private abbrev F (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) : ModuleCat.{u} A :=
  ModuleCat.of A (Fin G.m → A)

/-- The free module on the generators, placed in degree `n + 1`. -/
private noncomputable abbrev X (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  (single (ModuleCat.{u} A) (ComplexShape.up ℤ) (n + 1)).obj (F S G)

/-- The `P`-components of the generators. -/
private noncomputable def a (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : F S G ⟶ S.P.X (n + 1) :=
  ModuleCat.ofHom (Fintype.linearCombination A fun j ↦ (fst S.φ).val.v n (n + 1) rfl (G.c j))

/-- The negatives of the `M`-components of the generators. -/
private noncomputable def β (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : F S G ⟶ M.X n :=
  ModuleCat.ofHom (Fintype.linearCombination A fun j ↦ -(snd S.φ).v n n (add_zero n) (G.c j))

private lemma a_apply (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (r : Fin G.m → A) :
    a S G r = ∑ j, r j • (fst S.φ).val.v n (n + 1) rfl (G.c j) := by
  simp [a, Fintype.linearCombination_apply]

private lemma β_apply (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (r : Fin G.m → A) :
    β S G r = ∑ j, r j • -(snd S.φ).v n n (add_zero n) (G.c j) := by
  simp [β, Fintype.linearCombination_apply]

/-- The `P`-component of a cycle of the mapping cone is a cycle. -/
private lemma d_fst_c (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (j : Fin G.m) :
    S.P.d (n + 1) (n + 1 + 1) ((fst S.φ).val.v n (n + 1) rfl (G.c j)) = 0 := by
  rw [← neg_eq_zero, ← d_fst_v_apply S.φ n (n + 1) (n + 1 + 1) rfl rfl, G.d_c, map_zero]

/-- The two components of a cycle of the mapping cone are related by the differential. -/
private lemma d_snd_c (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (j : Fin G.m) :
    M.d n (n + 1) ((snd S.φ).v n n (add_zero n) (G.c j)) =
      -S.φ.f (n + 1) ((fst S.φ).val.v n (n + 1) rfl (G.c j)) := by
  have := d_snd_v_apply S.φ n (n + 1) rfl (G.c j)
  rw [G.d_c, map_zero] at this
  exact eq_neg_of_add_eq_zero_right this.symm

private lemma a_comp_d (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    (k : ℤ) (hk : (ComplexShape.up ℤ).Rel (n + 1) k) :
    a S G ≫ S.P.d (n + 1) k = 0 := by
  obtain rfl : n + 1 + 1 = k := hk
  refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
  rw [ModuleCat.comp_apply, a_apply]
  simp [map_sum, map_smul, d_fst_c]

/-- The chain map from the free module on the generators, in degree `n + 1`, to `P`. -/
private noncomputable def v (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : X S G ⟶ S.P := mkHomFromSingle (a S G) (a_comp_d S G)

/-- The homotopy that makes the composite of `v` with `φ` null. -/
private noncomputable def α (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : Cochain (X S G) M (-1) :=
  Cochain.single ((singleObjXSelf (ComplexShape.up ℤ) (n + 1) (F S G)).hom ≫ β S G) (-1)

private lemma β_comp_d (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : β S G ≫ M.d n (n + 1) = a S G ≫ S.φ.f (n + 1) := by
  refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, a_apply, β_apply]
  simp [map_sum, map_smul, map_neg, d_snd_c]

private lemma δ_α (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : δ (-1) 0 (α S G) = Cochain.ofHom (v S G ≫ S.φ) := by
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : p = q := by lia
  by_cases hp : p = n + 1
  · subst hp
    rw [δ_v (-1) 0 (by simp) _ (n + 1) (n + 1) hpq n (n + 1 + 1) (by lia) rfl]
    simp [α, v, β_comp_d]
  · exact (isZero_single_obj_X _ _ _ p hp).eq_of_src _ _

/-- The element of the free module on the generators with coordinates `r`, in degree `n + 1`. -/
private noncomputable abbrev e (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    (r : Fin G.m → A) : (X S G).X (n + 1) :=
  (singleObjXSelf (ComplexShape.up ℤ) (n + 1) (F S G)).inv r

private lemma v_f_e (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (r : Fin G.m → A) :
    (v S G).f (n + 1) (e S G r) = a S G r := by
  rw [v, mkHomFromSingle_f, ModuleCat.comp_apply, e, Iso.inv_hom_id_apply]

private lemma α_v_e (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (r : Fin G.m → A) :
    (α S G).v (n + 1) n (by lia) (e S G r) = β S G r := by
  rw [α, Cochain.single_v, ModuleCat.comp_apply, e, Iso.inv_hom_id_apply]

private lemma X_free_finite (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (j : ℤ) :
    Module.Free A ((X S G).X j) ∧ Module.Finite A ((X S G).X j) := by
  by_cases hj : j = n + 1
  · subst hj
    let f := (singleObjXSelf (ComplexShape.up ℤ) (n + 1) (F S G)).toLinearEquiv
    exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) _ (F S G) j hj)
    exact ⟨inferInstance, inferInstance⟩

/-- Away from degree `n`, the free module on the generators vanishes one degree up. -/
private lemma isZero_X_add_one (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    (i : ℤ) (hi : i ≠ n) : IsZero ((X S G).X (i + 1)) :=
  isZero_single_obj_X _ _ _ _ (by lia)

/-- The comparison map of the next stage. -/
private noncomputable abbrev φ' (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : mappingCone (v S G) ⟶ M :=
  desc (v S G) (α S G) S.φ (δ_α S G)

private lemma φ'_f_inr (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    (i : ℤ) (x : S.P.X i) :
    (φ' S G).f i ((inr (v S G)).f i x) = S.φ.f i x := by
  rw [← ModuleCat.comp_apply, inr_f_desc_f]

/-- A class of the new complex in degree `n + 1` whose image in the cohomology of `M` vanishes is
zero. -/
private lemma injective_homologyMap_φ' (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) :
    Function.Injective (homologyMap (φ' S G) (n + 1)) := by
  have hm : (ComplexShape.up ℤ).next (n + 1) = n + 1 + 1 := by simp
  have hp : (ComplexShape.up ℤ).prev (n + 1) = n := by simp
  rw [injective_iff_map_eq_zero]
  intro h hh
  obtain ⟨z', rfl⟩ := (mappingCone (v S G)).moduleCatKerHomologyClass_surjective hm h
  rw [homologyMap_moduleCatKerHomologyClass] at hh
  obtain ⟨⟨_, y, rfl⟩, hy⟩ := (M.exact_inclusion_moduleCatKerHomologyClass hm hp _).1 hh
  replace hy : M.d n (n + 1) y = (φ' S G).f (n + 1) z'.val := congrArg Subtype.val hy
  set z := (snd (v S G)).v (n + 1) (n + 1) (add_zero _) z'.val with hz
  have hz' : (inr (v S G)).f (n + 1) z = z'.val := by
    rw [hz, ← ModuleCat.comp_apply,
      snd_v_inr_f_of_isZero _ _ (isZero_X_add_one S G (n + 1) (by lia)), ModuleCat.id_apply]
  have hy' : M.d n (n + 1) y = S.φ.f (n + 1) z := by
    rw [hy, ← hz']
    exact φ'_f_inr S G (n + 1) z
  have hdz : S.P.d (n + 1) (n + 1 + 1) z = 0 := by
    apply Function.LeftInverse.injective (inr_f_snd_v_apply (v S G) (n + 1 + 1))
    rw [← Hom.comm_apply, hz', map_zero]
    exact LinearMap.mem_ker.1 z'.property
  -- the corresponding cycle of the mapping cone of `φ`
  let t : (mappingCone S.φ).X n := (inl S.φ).v (n + 1) n (by lia) z - (inr S.φ).f n y
  have ht : (mappingCone S.φ).d n (n + 1) t = 0 := by
    simp only [t, map_sub, inl_v_d_apply S.φ (n + 1) n (n + 1 + 1) (by lia) (by lia), hdz,
      map_zero, sub_zero, Hom.comm_apply, hy', sub_self]
  obtain ⟨r, w, hrw⟩ := G.span t ht
  have hfst := congrArg ((fst S.φ).val.v n (n + 1) rfl) hrw
  rw [map_add, map_sum, d_fst_v_apply S.φ (n - 1) n (n + 1) (by lia) rfl] at hfst
  simp only [t, map_sub, map_smul, inl_v_fst_v_apply, inr_f_fst_v_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, sub_zero] at hfst
  -- `z'` is the boundary of the free generators with coefficients `r`, up to a boundary of `P`
  let w' := (inl (v S G)).v (n + 1) n (by lia) (e S G r) -
    (inr (v S G)).f n ((fst S.φ).val.v (n - 1) n (by lia) w)
  have key : (mappingCone (v S G)).d n (n + 1) w' = z'.val := by
    rw [map_sub, inl_v_d_apply (v S G) (n + 1) n (n + 1 + 1) (by lia) (by lia), Hom.comm_apply,
      single_obj_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, sub_zero]
    rw [v_f_e, ← map_sub, ← hz', a_apply, ← hfst]
    abel_nf
  exact ((mappingCone (v S G)).exact_inclusion_moduleCatKerHomologyClass hm hp z').2
    ⟨⟨_, w', rfl⟩, Subtype.ext key⟩

private lemma φ'_f_inl_e (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    (r : Fin G.m → A) :
    (φ' S G).f n ((inl (v S G)).v (n + 1) n (by lia) (e S G r)) = β S G r := by
  rw [← ModuleCat.comp_apply, inl_v_desc_f, α_v_e]

/-- Every cycle of `M` in degree `n` is, up to a boundary, the image of a cycle of the new
complex. -/
private lemma surjective_homologyMap_φ' (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) :
    Function.Surjective (homologyMap (φ' S G) n) := by
  have hm : (ComplexShape.up ℤ).next n = n + 1 := by simp
  have hp : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  intro h
  obtain ⟨m, rfl⟩ := M.moduleCatKerHomologyClass_surjective hm h
  have hm' : M.d n (n + 1) m.val = 0 := m.property
  let t : (mappingCone S.φ).X n := (inr S.φ).f n m.val
  have ht : (mappingCone S.φ).d n (n + 1) t = 0 := by
    rw [Hom.comm_apply, hm', map_zero]
  obtain ⟨r, w, hrw⟩ := G.span t ht
  have hfst := congrArg ((fst S.φ).val.v n (n + 1) rfl) hrw
  rw [map_add, map_sum, d_fst_v_apply S.φ (n - 1) n (n + 1) (by lia) rfl] at hfst
  simp only [t, map_smul, inr_f_fst_v_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hfst
  have hsnd := congrArg ((snd S.φ).v n n (add_zero n)) hrw
  rw [map_add, map_sum, d_snd_v_apply S.φ (n - 1) n (by lia)] at hsnd
  simp only [t, map_smul, inr_f_snd_v_apply] at hsnd
  set p₂ := (fst S.φ).val.v (n - 1) n (by lia) w
  let x : (mappingCone (v S G)).X n :=
    (inr (v S G)).f n p₂ - (inl (v S G)).v (n + 1) n (by lia) (e S G r)
  have hx : (mappingCone (v S G)).d n (n + 1) x = 0 := by
    rw [map_sub, Hom.comm_apply, inl_v_d_apply (v S G) (n + 1) n (n + 1 + 1) (by lia) (by lia),
      single_obj_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, sub_zero]
    rw [v_f_e, ← map_sub, a_apply, ← add_neg_eq_zero.1 hfst, sub_self, map_zero]
  refine ⟨(mappingCone (v S G)).moduleCatKerHomologyClass hm ⟨x, hx⟩, ?_⟩
  rw [homologyMap_moduleCatKerHomologyClass, ← sub_eq_zero, ← map_sub]
  -- the image of `x` differs from `m` by a boundary of `M`
  have key : M.d (n - 1) n (-(snd S.φ).v (n - 1) (n - 1) (add_zero _) w) =
      (φ' S G).f n x - m.val := by
    rw [map_neg, ← hsnd]
    simp only [x, map_sub, φ'_f_inr, φ'_f_inl_e]
    rw [β_apply]
    simp only [smul_neg, Finset.sum_neg_distrib]
    abel
  exact (M.exact_inclusion_moduleCatKerHomologyClass hm hp _).2 ⟨⟨_, _, rfl⟩, Subtype.ext key⟩

private lemma free_finite_X (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) (i : ℤ) :
    Module.Free A ((mappingCone (v S G)).X i) ∧ Module.Finite A ((mappingCone (v S G)).X i) := by
  obtain ⟨_, _⟩ := X_free_finite S G (i + 1)
  have := S.free i
  have := S.finite i
  let f := homotopyCofiber.XEquiv (v S G) (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)
  exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩

private lemma quasiIsoAt_φ' (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    (i : ℤ) (hi : n < i) : QuasiIsoAt (φ' S G) i := by
  have hφ : inr (v S G) ≫ φ' S G = S.φ := inr_desc _ _ _ _
  by_cases hi' : i = n + 1
  · subst hi'
    rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
    refine ⟨injective_homologyMap_φ' S G, ?_⟩
    have h := (ModuleCat.epi_iff_surjective _).1 S.epi
    rw [← hφ, homologyMap_comp] at h
    intro y
    obtain ⟨x, hx⟩ := h y
    exact ⟨_, by rwa [ModuleCat.comp_apply] at hx⟩
  · have : QuasiIsoAt (inr (v S G)) i := quasiIsoAt_of_isIso_f _ i fun j hj _ ↦
      isIso_inr_f_of_isZero _ j (isZero_X_add_one S G j (by lia))
    have : QuasiIsoAt (inr (v S G) ≫ φ' S G) i := hφ ▸ S.quasiIsoAt i (by lia)
    exact quasiIsoAt_of_comp_left (inr (v S G)) (φ' S G) i

/-- The next stage: the mapping cone of the map from the free module on the generators to `P`,
with the comparison map that the generators induce. -/
private noncomputable def next (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n)
    : Stage M b n where
  P := mappingCone (v S G)
  φ := φ' S G
  le := by have := S.le; lia
  isZero i hi := by
    have := S.le
    have : S.P.IsStrictlyLE b := (isStrictlyLE_iff _ _).2 S.isZero
    have := isStrictlyLE_mappingCone (v S G) (n + 1) b b
    exact (mappingCone (v S G)).isZero_of_isStrictlyLE b i hi
  free i := (free_finite_X S G i).1
  finite i := (free_finite_X S G i).2
  quasiIsoAt := quasiIsoAt_φ' S G
  epi := (ModuleCat.epi_iff_surjective _).2 (surjective_homologyMap_φ' S G)

/-- The inclusion of a stage into the next one. -/
private noncomputable def ι (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) :
    S.P ⟶ (S.next G).P :=
  inr (v S G)

private lemma ι_φ (S : Stage M b (n + 1)) (G : Gens (mappingCone S.φ) n) :
    S.ι G ≫ (S.next G).φ = S.φ :=
  inr_desc _ _ _ (δ_α S G)

end Stage

end Construction

section Assembly

variable {A : Type u} [Ring A] {M : CochainComplex (ModuleCat.{u} A) ℤ} {b : ℤ}

/-- The input of the construction: the cohomology of `M` vanishes above `b`, and the cohomology of
the mapping cone of every stage is finitely generated one degree below the stage. -/
private structure Data (M : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) : Prop where
  isZero : ∀ i, b < i → IsZero (M.homology i)
  finite : ∀ (n : ℤ) (S : Stage M b (n + 1)), Module.Finite A ((mappingCone S.φ).homology n)

/-- The first stage: the zero complex. -/
private noncomputable def stageZero (hM : ∀ i, b < i → IsZero (M.homology i)) :
    Stage M b (b + 1) where
  P := 0
  φ := 0
  le := le_rfl
  isZero i _ := (eval _ _ i).map_isZero (isZero_zero _)
  free i := by
    have := ModuleCat.subsingleton_of_isZero (M := (0 : CochainComplex (ModuleCat.{u} A) ℤ).X i)
      ((eval _ _ i).map_isZero (isZero_zero _))
    infer_instance
  finite i := by
    have := ModuleCat.subsingleton_of_isZero (M := (0 : CochainComplex (ModuleCat.{u} A) ℤ).X i)
      ((eval _ _ i).map_isZero (isZero_zero _))
    infer_instance
  quasiIsoAt i hi := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h₁ := (homologyFunctor _ _ i).map_isZero
      (isZero_zero (CochainComplex (ModuleCat.{u} A) ℤ))
    exact ⟨⟨0, h₁.eq_of_src _ _, (hM i (by lia)).eq_of_src _ _⟩⟩
  epi := (hM (b + 1) (by lia)).epi _

/-- A choice of generators of the cohomology of the mapping cone of a stage. -/
private noncomputable def gens (D : Data M b) {n : ℤ} (S : Stage M b (n + 1)) :
    Gens (mappingCone S.φ) n :=
  Classical.choice (Gens.nonempty (D.finite n S))

/-- The stages of the construction: the stage `k` is constructed down to degree `b + 1 - k`. -/
private noncomputable def stage (D : Data M b) : (k : ℕ) → Stage M b (b + 1 - k)
  | 0 => (stageZero D.isZero).ofEq (by simp)
  | k + 1 =>
    (((stage D k).ofEq (show b + 1 - k = b - k + 1 by ring)).next
      (gens D ((stage D k).ofEq (show b + 1 - k = b - k + 1 by ring)))).ofEq (by push_cast; ring)

/-- The inclusion of a stage into the next one. -/
private noncomputable def stageMap (D : Data M b) (k : ℕ) :
    (stage D k).P ⟶ (stage D (k + 1)).P :=
  Stage.ι _ (gens D ((stage D k).ofEq (show b + 1 - k = b - k + 1 by ring)))

private lemma stageMap_φ (D : Data M b) (k : ℕ) :
    stageMap D k ≫ (stage D (k + 1)).φ = (stage D k).φ :=
  Stage.ι_φ _ _

private lemma isIso_stageMap_f (D : Data M b) (k : ℕ) (i : ℤ) (hi : b - k < i) :
    IsIso ((stageMap D k).f i) :=
  isIso_inr_f_of_isZero (Stage.v _ _) i (Stage.isZero_X_add_one _ _ i (by lia))

/-- The sequence of stages. -/
private noncomputable abbrev seq (D : Data M b) : ℕ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  Functor.ofSequence (stageMap D)

/-- In each degree, the sequence of stages is eventually constant. -/
private lemma isEventuallyConstantFrom (D : Data M b) (i : ℤ) (k₀ : ℕ)
    (hk₀ : b - k₀ < i) :
    (seq D ⋙ eval _ _ i).IsEventuallyConstantFrom k₀ :=
  Functor.isEventuallyConstantFrom_of_isIso_map_succ fun k hk ↦ by
    rw [Functor.comp_map, eval_map]
    -- `Order.succ k` is `k + 1` only by definition, so restate the map in the form of
    -- `Functor.ofSequence_map_homOfLE_succ`.
    change IsIso (((seq D).map (homOfLE (Nat.le_add_right k 1))).f i)
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact isIso_stageMap_f D k i (by lia)

/-- The comparison maps of the stages, as a cocone. -/
private noncomputable def cocone (D : Data M b) : Cocone (seq D) where
  pt := M
  ι := NatTrans.ofSequence (fun k ↦ (stage D k).φ) fun k ↦ by
    simp [stageMap_φ]

private lemma isIso_ι_f (D : Data M b) (k : ℕ) (i : ℤ) (hk : b - k < i) :
    IsIso ((colimit.ι (seq D) k).f i) :=
  (isEventuallyConstantFrom D i k hk).isIso_ι_of_isColimit
    (isColimitOfPreserves (eval _ _ i) (colimit.isColimit _))

private lemma quasiIsoAt_ι (D : Data M b) (k : ℕ) (i : ℤ) (hk : b - k < i - 1) :
    QuasiIsoAt (colimit.ι (seq D) k) i :=
  quasiIsoAt_of_isIso_f _ i fun j hj _ ↦ isIso_ι_f D k j (by lia)

private lemma ι_desc (D : Data M b) (k : ℕ) :
    colimit.ι (seq D) k ≫ colimit.desc (seq D) (cocone D) = (stage D k).φ :=
  colimit.ι_desc _ _

/-- The colimit of the stages is a bounded above complex of finite free modules,
quasi-isomorphic to `M`. -/
private lemma exists_quasiIso (D : Data M b) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (φ : P ⟶ M), P.IsStrictlyLE b ∧
      QuasiIso φ ∧ ∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i) := by
  refine ⟨colimit (seq D), colimit.desc (seq D) (cocone D), (isStrictlyLE_iff _ _).2 fun i hi ↦
    ?_, ⟨fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · have := isIso_ι_f D 0 i (by lia)
    exact ((stage D 0).isZero i hi).of_iso (asIso ((colimit.ι (seq D) 0).f i)).symm
  · let k := (b - i + 2).toNat
    have h₁ := quasiIsoAt_ι D k i (by lia)
    have h₂ : QuasiIsoAt (colimit.ι (seq D) k ≫ colimit.desc (seq D) (cocone D)) i := by
      rw [ι_desc]
      exact (stage D k).quasiIsoAt i (by lia)
    exact quasiIsoAt_of_comp_left (hφ := h₁) (hφφ' := h₂) _ _ i
  · let k := (b - i + 1).toNat
    have := isIso_ι_f D k i (by lia)
    have : Module.Free A (((seq D).obj k).X i) := (stage D k).free i
    have : Module.Finite A (((seq D).obj k).X i) := (stage D k).finite i
    let f := (asIso ((colimit.ι (seq D) k).f i)).toLinearEquiv
    exact ⟨Module.Free.of_equiv f, Module.Finite.equiv f⟩

end Assembly

end MappingConeResolution

open MappingConeResolution in
/-- **A criterion for finite free models.** Let `M` be a complex of modules over a ring `A` whose
cohomology vanishes above `b`. Suppose that for every map `φ : P ⟶ M` from a complex `P` of
finitely generated free modules vanishing above `b` whose mapping cone is exact in every degree
`≥ n + 1`, the cohomology of the mapping cone in degree `n` is finitely generated. Then `M`
receives a quasi-isomorphism from a complex of finitely generated free modules vanishing above `b`.
-/
theorem exists_quasiIso_finite_free_of_finite_homology_mappingCone {A : Type u} [Ring A]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) (hM : ∀ i, b < i → IsZero (M.homology i))
    (h : ∀ (n : ℤ) (P : CochainComplex (ModuleCat.{u} A) ℤ) (φ : P ⟶ M), P.IsStrictlyLE b →
      (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) →
      (∀ i, n + 1 ≤ i → (mappingCone φ).ExactAt i) →
      Module.Finite A ((mappingCone φ).homology n)) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (φ : P ⟶ M), P.IsStrictlyLE b ∧
      QuasiIso φ ∧ ∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i) :=
  exists_quasiIso ⟨hM, fun n S ↦ h n S.P S.φ ((isStrictlyLE_iff _ _).2 S.isZero)
    (fun i ↦ ⟨S.free i, S.finite i⟩) fun i hi ↦ by
      rw [exactAt_mappingCone_iff]
      have h₁ : ∀ j, n + 1 < j → IsIso (homologyMap S.φ j) := fun j hj ↦
        have := S.quasiIsoAt j hj; inferInstance
      refine ⟨?_, have := h₁ (i + 1) (by lia); inferInstance⟩
      rcases hi.lt_or_eq with hi | rfl
      · have := h₁ i hi; infer_instance
      · exact S.epi⟩

end CochainComplex
