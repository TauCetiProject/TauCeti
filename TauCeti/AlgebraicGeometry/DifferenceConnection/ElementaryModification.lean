/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Regularization
public import TauCeti.AlgebraicGeometry.DifferenceConnection.SingularSupport
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Degree
import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Gluing

/-!
# Elementary modifications of rational difference connections

At a simple zero (`E_a ⋖ A⁻¹((σ^* E)_a)`) or simple pole (`A⁻¹((σ^* E)_a) ⋖ E_a`), regularizing
at `a` moves the singularity to `σ⁻¹ a` when `σ⁻¹ a` is nonsingular and changes the bundle degree
by `±deg(a)` on a proper integral curve. `InverseRegularizesAt` modifies the lattice at `σ b` to
move a singularity from `b` to `σ b` and reverses the degree change. We also assemble finite
compositions over sets disjoint from their `σ⁻¹`-images.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definition 1.7 and Remark 1.8 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory TopologicalSpace Submodule
open scoped AlgebraicGeometry Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {σ : X ≅ X}

private theorem inv_ne_self {a : X} (ha : σ.hom a ≠ a) : σ.inv a ≠ a := fun h ↦
  ha ((congrArg σ.hom h).symm.trans (Scheme.inv_hom_apply σ a))

private theorem hom_hom_ne_self {a : X} (ha : σ.hom a ≠ a) : σ.hom (σ.hom a) ≠ σ.hom a := fun h ↦
  ha (by have := congrArg σ.inv h; simpa only [Scheme.hom_inv_apply] using this)

variable [IsIntegral X]

private theorem hom_ne_self_of_mem {A : RationalDifferenceConnection σ} {a : X}
    (ha : a ∈ A.singularSupport) (hreg : σ.inv a ∉ A.singularSupport) : σ.hom a ≠ a := fun h ↦
  hreg (by have := congrArg σ.inv h; rw [Scheme.hom_inv_apply] at this; exact this ▸ ha)

private theorem modifiedLattice_eq_of_notMem_ss {A : RationalDifferenceConnection σ}
    {x : X} (hreg : x ∉ A.singularSupport) :
    modifiedLattice A.connectionIso x = A.bundle.localLattice x :=
  not_not.mp (mt (A.mem_singularSupport_iff_modifiedLattice_ne x).mpr hreg)

private theorem mem_ss_of_covBy {A : RationalDifferenceConnection σ} {a : X}
    (h : A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ∨
      modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a) : a ∈ A.singularSupport :=
  (A.mem_singularSupport_iff_modifiedLattice_ne a).mpr (h.elim CovBy.ne' CovBy.ne)

/-! ### Semilinear Frobenius on stalk subrings -/

private local instance (x : X) :
    RingHomInvPair (Scheme.stalkSubringEquivOfIso σ x).toRingHom
      (Scheme.stalkSubringEquivOfIso σ x).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (Scheme.stalkSubringEquivOfIso σ x)

private local instance (x : X) :
    RingHomInvPair (Scheme.stalkSubringEquivOfIso σ x).symm.toRingHom
      (Scheme.stalkSubringEquivOfIso σ x).toRingHom :=
  RingHomInvPair.of_ringEquiv (Scheme.stalkSubringEquivOfIso σ x).symm

private theorem frob_smul_stalk (A : RationalDifferenceConnection σ) (x : X)
    (r : X.stalkSubring (σ.hom x)) (v : ((genericFiber X).obj A.bundle).obj) :
    A.toFrobeniusModule.obj.frobenius (r • v) =
      Scheme.stalkSubringEquivOfIso σ x r • A.toFrobeniusModule.obj.frobenius v := by
  change A.toFrobeniusModule.obj.frobenius ((r : X.functionField) • v) =
    ((Scheme.stalkSubringEquivOfIso σ x r : X.stalkSubring x) : X.functionField) •
      A.toFrobeniusModule.obj.frobenius v
  rw [A.toFrobeniusModule.obj.frobenius.map_smulₛₗ, Scheme.coe_stalkSubringEquivOfIso_apply]

private noncomputable def frobMap (A : RationalDifferenceConnection σ) (x : X) :
    ((genericFiber X).obj A.bundle).obj →ₛₗ[(Scheme.stalkSubringEquivOfIso σ x).toRingHom]
      ((genericFiber X).obj A.bundle).obj where
  toFun := A.toFrobeniusModule.obj.frobenius
  map_add' := map_add _
  map_smul' := frob_smul_stalk A x

private noncomputable def frobEquiv (A : RationalDifferenceConnection σ) (x : X) :
    ((genericFiber X).obj A.bundle).obj ≃ₛₗ[(Scheme.stalkSubringEquivOfIso σ x).toRingHom]
      ((genericFiber X).obj A.bundle).obj :=
  LinearEquiv.ofBijective (frobMap A x) A.frobenius_bijective

private theorem frobMap_localLattice (A : RationalDifferenceConnection σ) (x : X) :
    (A.bundle.localLattice (σ.hom x)).map (frobMap A x) = modifiedLattice A.connectionIso x :=
  SetLike.coe_injective (by rw [Submodule.map_coe, coe_modifiedLattice_connectionIso]; rfl)

private theorem frobMap_covBy_iff (A : RationalDifferenceConnection σ) (x : X)
    (L M : Submodule (X.stalkSubring (σ.hom x)) ((genericFiber X).obj A.bundle).obj) :
    L.map (frobMap A x) ⋖ M.map (frobMap A x) ↔ L ⋖ M :=
  apply_covBy_apply_iff (Submodule.orderIsoMapComapOfBijective (frobMap A x) A.frobenius_bijective)

private theorem comap_frobMap_basis (B : RationalDifferenceConnection σ) (b : X) :
    let M := (B.bundle.localLattice b).comap (frobMap B b)
    let e := frobEquiv B b
    let b0 := Module.Free.chooseBasis (X.stalkSubring b) (B.bundle.localLattice b)
    let v i : M := ⟨e.symm (b0 i).val, by
      change B.toFrobeniusModule.obj.frobenius (e.symm (b0 i).val) ∈ B.bundle.localLattice b
      have : B.toFrobeniusModule.obj.frobenius (e.symm (b0 i).val) = (b0 i).val :=
        e.apply_symm_apply _
      rw [this]; exact (b0 i).property⟩
    LinearIndependent (X.stalkSubring (σ.hom b)) v ∧
      ⊤ ≤ Submodule.span (X.stalkSubring (σ.hom b)) (Set.range v) := by
  intro M e b0 v
  let r := Scheme.stalkSubringEquivOfIso σ b
  have hli : LinearIndependent (X.stalkSubring (σ.hom b)) v := linearIndependent_iff'.mpr
    fun s g hg i hi ↦ r.injective (by
      have h0 : (∑ j ∈ s, r (g j) • b0 j) = 0 := Subtype.ext (by
        have h := congrArg (fun x : M ↦ B.toFrobeniusModule.obj.frobenius x.val) hg
        simp only [ZeroMemClass.coe_zero, map_zero, Submodule.coe_sum, map_sum,
          SetLike.val_smul] at h
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
        rw [SetLike.val_smul, frob_smul_stalk]
        exact congrArg (r (g j) • ·) (e.apply_symm_apply (b0 j).val).symm)
      simpa only [map_zero] using
        (linearIndependent_iff'.mp b0.linearIndependent) s (fun j ↦ r (g j)) h0 i hi)
  have hmem_M (u : B.bundle.localLattice b) : e.symm u.val ∈ M := by
    change B.toFrobeniusModule.obj.frobenius (e.symm u.val) ∈ B.bundle.localLattice b
    have : B.toFrobeniusModule.obj.frobenius (e.symm u.val) = u.val := e.apply_symm_apply _
    rw [this]; exact u.property
  refine ⟨hli, fun ⟨y, hy⟩ _ ↦ ?_⟩
  have hind : ∀ u ∈ Submodule.span (X.stalkSubring b) (Set.range b0),
      (⟨e.symm u.val, hmem_M u⟩ : M) ∈ Submodule.span (X.stalkSubring (σ.hom b)) (Set.range v) :=
    fun _ hu ↦ Submodule.span_induction
      (fun _ ⟨i, hi⟩ ↦ by subst hi; exact Submodule.subset_span ⟨i, rfl⟩)
      (by rw [show (⟨e.symm (0 : B.bundle.localLattice b).val, hmem_M 0⟩ : M) = 0 from
            Subtype.ext (map_zero e.symm)]; exact zero_mem _)
      (fun a c _ _ ha hc ↦ by
        rw [show (⟨e.symm (a + c).val, hmem_M (a + c)⟩ : M) =
              ⟨e.symm a.val, hmem_M a⟩ + ⟨e.symm c.val, hmem_M c⟩ from
            Subtype.ext (map_add e.symm a.val c.val)]; exact add_mem ha hc)
      (fun c a _ ha ↦ by
        rw [show (⟨e.symm (c • a).val, hmem_M (c • a)⟩ : M) =
              r.symm c • ⟨e.symm a.val, hmem_M a⟩ from
            Subtype.ext (e.symm.map_smulₛₗ c a.val)]
        exact Submodule.smul_mem _ _ ha) hu
  have := hind ⟨B.toFrobeniusModule.obj.frobenius y, hy⟩ (by rw [b0.span_eq]; trivial)
  convert this using 1; exact Subtype.ext (e.symm_apply_apply y).symm

private theorem free_and_full_comap_frobMap (B : RationalDifferenceConnection σ) (b : X) :
    let M := (B.bundle.localLattice b).comap (frobMap B b)
    Module.Free (X.stalkSubring (σ.hom b)) M ∧ M.IsFullLattice X.functionField := by
  intro M
  let e := frobEquiv B b
  obtain ⟨hli, hsp⟩ := comap_frobMap_basis B b
  let b0 := Module.Free.chooseBasis (X.stalkSubring b) (B.bundle.localLattice b)
  let bm := Module.Basis.mk hli hsp
  have : Module.Finite (X.stalkSubring b) (B.bundle.localLattice b) :=
    Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg X.functionField _)
  have : Finite (Module.Free.ChooseBasisIndex (X.stalkSubring b) (B.bundle.localLattice b)) :=
    Module.Finite.finite_basis b0
  have hspan : Submodule.span X.functionField (M : Set _) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    have hw : e w ∈ Submodule.span X.functionField (B.bundle.localLattice b : Set _) := by
      rw [Submodule.IsFullLattice.span_eq_top]; trivial
    have hmem : e.symm (e w) ∈ Submodule.span X.functionField (M : Set _) :=
      Submodule.span_induction
        (fun y hy ↦ Submodule.subset_span (by
          change B.toFrobeniusModule.obj.frobenius (e.symm y) ∈ B.bundle.localLattice b
          have : B.toFrobeniusModule.obj.frobenius (e.symm y) = y := e.apply_symm_apply y
          rwa [this]))
        (by rw [map_zero e.symm]; exact zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [map_add e.symm x y]; exact add_mem hx hy)
        (fun c x _ hx ↦ by
          obtain ⟨s, hs⟩ := (Scheme.Hom.functionFieldEquiv σ.hom).surjective c
          rw [Scheme.Hom.functionFieldEquiv_apply] at hs
          have := Submodule.smul_mem _ s hx
          rwa [show s • e.symm x = e.symm (c • x) from B.frobenius_bijective.injective (by
            change B.toFrobeniusModule.obj.frobenius (s • e.symm x) = e (e.symm (c • x))
            rw [map_smulₛₗ, e.apply_symm_apply, hs]
            exact congrArg (c • ·) (e.apply_symm_apply x))] at this) hw
    rwa [e.symm_apply_apply] at hmem
  have hMeq : M = Submodule.span (X.stalkSubring (σ.hom b)) (Set.range fun i ↦ (bm i).val) :=
    calc M = Submodule.map M.subtype ⊤ := (Submodule.map_subtype_top M).symm
      _ = Submodule.map M.subtype (Submodule.span _ (Set.range bm)) := by rw [bm.span_eq]
      _ = Submodule.span _ (Set.range fun i ↦ (bm i).val) := by
          rw [Submodule.map_span]; congr 1; ext w; simp [Set.mem_image, Set.mem_range]
  refine ⟨Module.Free.of_basis bm, ?_⟩
  rw [hMeq]
  exact Submodule.isFullLattice_span (Set.finite_range _)
    (by rw [← Submodule.span_span_of_tower (X.stalkSubring (σ.hom b)), ← hMeq, hspan])

private theorem covBy_iff_of_iso {A B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) (x : X) :
    let u := WithRationalHom.fiberIso e
    (B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x ↔
      modifiedLattice u x ⋖ (modifiedLattice u (σ.hom x)).map (frobMap A x)) ∧
    (modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x ↔
      (modifiedLattice u (σ.hom x)).map (frobMap A x) ⋖ modifiedLattice u x) := by
  intro u
  let f : ((genericFiber X).obj B.bundle).obj ≃ₗ[X.stalkSubring x]
      ((genericFiber X).obj A.bundle).obj :=
    ((finiteProjectiveModules _).ι.mapIso u.symm).toLinearEquiv.restrictScalars (X.stalkSubring x)
  have hB : (B.bundle.localLattice x).map f.toLinearMap = modifiedLattice u x :=
    (modifiedLattice_def u x).symm
  have hM : (modifiedLattice B.connectionIso x).map f.toLinearMap =
      (modifiedLattice u (σ.hom x)).map (frobMap A x) :=
    SetLike.coe_injective (by
      rw [Submodule.map_coe, Submodule.map_coe]; exact (image_frobenius_modifiedLattice e x).symm)
  let o := Submodule.orderIsoMapComap f
  exact ⟨by simpa only [o, Submodule.orderIsoMapComap_apply, hB, hM] using
      (apply_covBy_apply_iff o (a := B.bundle.localLattice x)
        (b := modifiedLattice B.connectionIso x)).symm,
    by simpa only [o, Submodule.orderIsoMapComap_apply, hB, hM] using
      (apply_covBy_apply_iff o (a := modifiedLattice B.connectionIso x)
        (b := B.bundle.localLattice x)).symm⟩

/-! ### Forward elementary modifications -/

section Forward

variable {A B C : RationalDifferenceConnection σ}
  {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}

/-- Regularizing `a` when `σ⁻¹ a` is nonsingular moves the singularity from `a` to `σ⁻¹ a`. -/
theorem RegularizesOn.singularSupport_singleton (he : RegularizesOn e {a})
    (ha : a ∈ A.singularSupport) (hreg : σ.inv a ∉ A.singularSupport) :
    B.singularSupport = insert (σ.inv a) (A.singularSupport \ {a}) := by
  have hne := hom_ne_self_of_mem ha hreg
  have hs := A.singularSupport_modify (WithRationalHom.fiberIso e) (S := {a})
    (fun x _ hmem ↦ by
      have hx := congrArg σ.inv (Set.mem_singleton_iff.mp hmem.2)
      rw [Scheme.hom_inv_apply] at hx; rwa [hx])
    (fun x hx ↦ Set.mem_singleton_iff.mp hx ▸
      he.modifiedLattice_eq_of_notMem (Set.mem_singleton a) (Set.notMem_singleton_iff.mpr hne))
    (fun x hx ↦ ((regularizesOn_def e {a}).mp he).1 x hx)
  rw [modify_fiberIso] at hs
  have hpre : σ.hom ⁻¹' (A.singularSupport ∩ {a}) = {σ.inv a} := Set.ext fun x ↦ by
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h.2, Scheme.hom_inv_apply],
      fun h ↦ ⟨by rw [h, Scheme.inv_hom_apply]; exact ha, by rw [h, Scheme.inv_hom_apply]⟩⟩
  rwa [hpre, Set.union_comm, Set.singleton_union] at hs

private theorem RegularizesOn.covBy_apply_of_hom {s : Set X} (he : RegularizesOn e s) {b : X}
    (has : σ.hom b ∈ s) (hns : σ.hom (σ.hom b) ∉ s) (his : b ∉ s) (hreg : b ∉ A.singularSupport) :
    (A.bundle.localLattice (σ.hom b) ⋖ modifiedLattice A.connectionIso (σ.hom b) ↔
      B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b) ∧
    (modifiedLattice A.connectionIso (σ.hom b) ⋖ A.bundle.localLattice (σ.hom b) ↔
      modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b) := by
  have hreg' := (frobMap_localLattice A b).trans (modifiedLattice_eq_of_notMem_ss hreg)
  obtain ⟨h1, h2⟩ := covBy_iff_of_iso e b
  rw [((regularizesOn_def e s).mp he).1 b his, he.modifiedLattice_eq_of_notMem has hns, ← hreg']
    at h1 h2
  exact ⟨(frobMap_covBy_iff A b _ _).symm.trans h1.symm,
    (frobMap_covBy_iff A b _ _).symm.trans h2.symm⟩

/-- Regularizing a simple zero at `a` with nonsingular `σ⁻¹ a` moves it to `σ⁻¹ a`. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply (he : RegularizesOn e {a})
    (hz : A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a)
    (hreg : σ.inv a ∉ A.singularSupport) :
    B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a) := by
  have hne := hom_ne_self_of_mem (mem_ss_of_covBy (Or.inl hz)) hreg
  have hinv := inv_ne_self hne
  generalize hb : σ.inv a = b at hreg hinv ⊢
  have hab : a = σ.hom b := (Scheme.inv_hom_apply σ a).symm.trans (congrArg σ.hom hb); subst hab
  exact (he.covBy_apply_of_hom (Set.mem_singleton _) (Set.notMem_singleton_iff.mpr hne)
    (Set.notMem_singleton_iff.mpr hinv) hreg).1.mp hz

/-- Regularizing a simple pole at `a` with nonsingular `σ⁻¹ a` moves it to `σ⁻¹ a`. -/
theorem RegularizesOn.connectionIso_covBy_inv_apply (he : RegularizesOn e {a})
    (hp : modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a)
    (hreg : σ.inv a ∉ A.singularSupport) :
    modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a) := by
  have hne := hom_ne_self_of_mem (mem_ss_of_covBy (Or.inr hp)) hreg
  have hinv := inv_ne_self hne
  generalize hb : σ.inv a = b at hreg hinv ⊢
  have hab : a = σ.hom b := (Scheme.inv_hom_apply σ a).symm.trans (congrArg σ.hom hb); subst hab
  exact (he.covBy_apply_of_hom (Set.mem_singleton _) (Set.notMem_singleton_iff.mpr hne)
    (Set.notMem_singleton_iff.mpr hinv) hreg).2.mp hp

/-- Away from `s` and `σ⁻¹(s)`, a regularization on `s` preserves simple zeros and poles. -/
theorem RegularizesOn.covBy_connectionIso_iff_of_notMem {s : Set X} (he : RegularizesOn e s)
    {x : X} (hx : x ∉ s) (hx' : x ∉ σ.inv '' s) :
    (B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x ↔
      A.bundle.localLattice x ⋖ modifiedLattice A.connectionIso x) ∧
    (modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x ↔
      modifiedLattice A.connectionIso x ⋖ A.bundle.localLattice x) := by
  have hsx : σ.hom x ∉ s := fun h ↦ hx' ⟨σ.hom x, h, Scheme.hom_inv_apply σ x⟩
  obtain ⟨h1, h2⟩ := covBy_iff_of_iso e x
  simp only [((regularizesOn_def e s).mp he).1 x hx,
    ((regularizesOn_def e s).mp he).1 (σ.hom x) hsx, frobMap_localLattice] at h1 h2
  exact ⟨h1, h2⟩

private theorem RegularizesOn.deg_sub_eq_idx (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {p : CodimensionOnePoint X} (he : RegularizesOn e {(p : X)}) (hp : σ.hom (p : X) ≠ (p : X)) :
    degree k B.bundle - degree k A.bundle =
      (modifiedLattice A.connectionIso (p : X)).lengthIndex (A.bundle.localLattice (p : X)) *
        (X ↘ Spec (.of k)).residueDegree p := by
  rw [degree_sub_degree_eq_lengthIndex_mul_residueDegree (WithRationalHom.fiberIso e) k hd p
    (fun x hx ↦ by
      rw [((regularizesOn_def e {(p : X)}).mp he).1 x
        (Set.notMem_singleton_iff.mpr (mt Subtype.ext hx)), Submodule.lengthIndex_self]),
    he.modifiedLattice_eq_of_notMem (Set.mem_singleton _) (Set.notMem_singleton_iff.mpr hp)]

/-- Regularizing a simple zero at `p` increases bundle degree by `deg p`. -/
theorem RegularizesOn.degree_sub_degree_eq_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {p : CodimensionOnePoint X} (he : RegularizesOn e {(p : X)}) (hp : σ.hom (p : X) ≠ (p : X))
    (hz : A.bundle.localLattice (p : X) ⋖ modifiedLattice A.connectionIso (p : X)) :
    degree k B.bundle - degree k A.bundle = (X ↘ Spec (.of k)).residueDegree p := by
  rw [he.deg_sub_eq_idx k hd hp, (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hz).2, one_mul]

/-- Regularizing a simple pole at `p` decreases bundle degree by `deg p`. -/
theorem RegularizesOn.degree_sub_degree_eq_of_covBy_symm (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {p : CodimensionOnePoint X} (he : RegularizesOn e {(p : X)}) (hp : σ.hom (p : X) ≠ (p : X))
    (hpole : modifiedLattice A.connectionIso (p : X) ⋖ A.bundle.localLattice (p : X)) :
    degree k B.bundle - degree k A.bundle = -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  rw [he.deg_sub_eq_idx k hd hp, ← Submodule.neg_lengthIndex,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hpole).2, neg_one_mul]

/-- Two regularizations at the same nonfixed point `a` are uniquely isomorphic over `A`; unlike
`RegularizesOn.existsUnique_mapIso`, this singleton version drops the Noetherian and dimension
hypotheses. -/
theorem RegularizesOn.existsUnique_mapIso_singleton
    {f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e {a}) (hf : RegularizesOn f {a}) (ha : σ.hom a ≠ a) :
    ∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f :=
  (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq e f).mpr fun x ↦ by
    classical
    by_cases hx : x = a
    · subst hx
      exact (he.modifiedLattice_eq_of_notMem (Set.mem_singleton x)
          (Set.notMem_singleton_iff.mpr ha)).trans
        (hf.modifiedLattice_eq_of_notMem (Set.mem_singleton x)
          (Set.notMem_singleton_iff.mpr ha)).symm
    · exact (((regularizesOn_def e {a}).mp he).1 x (Set.notMem_singleton_iff.mpr hx)).trans
        (((regularizesOn_def f {a}).mp hf).1 x (Set.notMem_singleton_iff.mpr hx)).symm

end Forward

/-! ### Inverse elementary modifications -/

/-- A rational horizontal isomorphism modifying only the lattice at `σ b` and making the target
connection regular and invertible at `b`. -/
def InverseRegularizesAt {B C : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C) (b : X) : Prop :=
  (∀ x ≠ σ.hom b, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
  modifiedLattice C.connectionIso b = C.bundle.localLattice b

/-- Unfolding characterization of `InverseRegularizesAt`. -/
theorem inverseRegularizesAt_def {B C : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C) (b : X) :
    InverseRegularizesAt f b ↔
      (∀ x ≠ σ.hom b, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
      modifiedLattice C.connectionIso b = C.bundle.localLattice b :=
  Iff.rfl

private theorem modifiedLattice_symm_eq_iff {A B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) (x : X) :
    modifiedLattice (WithRationalHom.fiberIso e.symm) x = B.bundle.localLattice x ↔
      modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x := by
  let u := WithRationalHom.fiberIso e
  have h1 (v) : (WithRationalHom.fiberIso e.symm).hom.hom (u.hom.hom v) = v := by
    rw [WithRationalHom.fiberIso_symm, Iso.symm_hom]; exact Iso.hom_inv_id_apply u v
  exact ⟨fun h ↦ Submodule.ext fun v ↦ by
      rw [mem_modifiedLattice_iff]; have hv := Eq.to_iff (congrArg (u.hom.hom v ∈ ·) h)
      rw [mem_modifiedLattice_iff, h1] at hv; exact hv.symm,
    fun h ↦ Submodule.ext fun w ↦ by
      rw [mem_modifiedLattice_iff]; have hw := Eq.to_iff (congrArg (u.inv.hom w ∈ ·) h)
      have hc : (WithRationalHom.fiberIso e).hom.hom (u.inv.hom w) = w := Iso.inv_hom_id_apply u w
      rw [mem_modifiedLattice_iff, hc] at hw; rw [WithRationalHom.fiberIso_symm, Iso.symm_hom]
      exact hw.symm⟩

section Inverse

variable {A B C D : RationalDifferenceConnection σ}
  {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C} {b : X}

/-- Inverting a forward regularization at `a` gives an inverse regularization at `σ⁻¹ a`. -/
theorem RegularizesOn.inverseRegularizesAt_symm
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}
    (he : RegularizesOn e {a}) (hreg : σ.inv a ∉ A.singularSupport) :
    InverseRegularizesAt e.symm (σ.inv a) :=
  ⟨fun x hx ↦ (modifiedLattice_symm_eq_iff e x).mpr
      (((regularizesOn_def e {a}).mp he).1 x
        (Set.notMem_singleton_iff.mpr (by rwa [Scheme.inv_hom_apply] at hx))),
    modifiedLattice_eq_of_notMem_ss hreg⟩

/-- Inverting an inverse regularization at `b` gives a forward regularization at `σ b`. -/
theorem InverseRegularizesAt.regularizesOn_symm (hf : InverseRegularizesAt f b)
    (hreg : σ.hom b ∉ B.singularSupport) : RegularizesOn f.symm {σ.hom b} :=
  (regularizesOn_def f.symm {σ.hom b}).mpr
    ⟨fun _ hx ↦ (modifiedLattice_symm_eq_iff f _).mpr (hf.1 _ (Set.notMem_singleton_iff.mp hx)),
      fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ modifiedLattice_eq_of_notMem_ss hreg⟩

/-- On a Noetherian integral curve, any nonfixed `b` admits an inverse modification at `σ b`. -/
theorem exists_inverseRegularizesAt [NoetherianSpace X] (B : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (b : X) (hb : σ.hom b ≠ b) :
    ∃ (C : RationalDifferenceConnection σ)
      (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C),
      InverseRegularizesAt f b := by
  classical
  let L := Function.update B.bundle.localLattice (σ.hom b)
    ((B.bundle.localLattice b).comap (frobMap B b))
  obtain ⟨hfree, hfull⟩ := free_and_full_comap_frobMap B b
  have := (Function.forall_update_iff B.bundle.localLattice
    (fun x N ↦ Module.Free (X.stalkSubring x) N)).mpr ⟨hfree, fun _ _ ↦ inferInstance⟩
  have := (Function.forall_update_iff B.bundle.localLattice
    (fun _ N ↦ N.IsFullLattice X.functionField)).mpr ⟨hfull, fun _ _ ↦ inferInstance⟩
  obtain ⟨F, g0, hg0⟩ := exists_forall_modelLattice_eq_of_eventually_eq L B.bundle
    (LinearEquiv.refl _ _) hX (by
      filter_upwards [Filter.eventually_cofinite_ne (σ.hom b)] with x hx
      rw [modelLattice_refl]; exact Function.update_of_ne hx _ _)
  let g := (finiteProjectiveModules X.functionField).isoMk (X := (genericFiber X).obj B.bundle)
    (Y := (genericFiber X).obj F) g0.symm.toModuleIso
  have hg' (x : X) : modifiedLattice g x = L x := by
    have he : ((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv = g0 := by
      ext v; simp [g, Iso.toLinearEquiv_apply, ObjectProperty.ι_map]
    rw [modifiedLattice_eq_modelLattice, he, hg0 x]
  let f := B.modifyIso g
  have hf' (x : X) : modifiedLattice (WithRationalHom.fiberIso f) x = L x := by
    rw [show WithRationalHom.fiberIso f = g from B.fiberIso_modifyIso g]; exact hg' x
  refine ⟨_, f, fun x hx ↦ (hf' x).trans (Function.update_of_ne hx _ _), ?_⟩
  rw [modifiedLattice_connectionIso_eq_iff f b, hf', hf']
  simp only [L, Function.update_self, Function.update_of_ne hb.symm]
  exact Set.ext fun v ↦ ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hv ↦ by
    obtain ⟨y, hy⟩ := B.frobenius_bijective.surjective v
    exact ⟨y, by
      change B.toFrobeniusModule.obj.frobenius y ∈ B.bundle.localLattice b; rwa [hy], hy⟩⟩

/-- Two inverse regularizations at the same nonfixed `b` are uniquely isomorphic over `B`. -/
theorem InverseRegularizesAt.existsUnique_mapIso
    {f₂ : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj D}
    (h₁ : InverseRegularizesAt f b) (h₂ : InverseRegularizesAt f₂ b) (hb : σ.hom b ≠ b) :
    ∃! φ : C ≅ D, (toWithRationalHom σ).mapIso φ = f.symm ≪≫ f₂ := by
  classical
  have hlat {E : RationalDifferenceConnection σ}
      {g : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj E}
      (hg : InverseRegularizesAt g b) :
      modifiedLattice (WithRationalHom.fiberIso g) (σ.hom b) =
        (B.bundle.localLattice b).comap (frobMap B b) := by
    have h := (modifiedLattice_connectionIso_eq_iff g b).mp hg.2
    rw [hg.1 b hb.symm] at h
    exact Submodule.ext fun v ↦ ⟨fun hv ↦ (Set.ext_iff.mp h _).mp ⟨v, hv, rfl⟩,
      fun hv ↦ by obtain ⟨w, hw, heq⟩ := (Set.ext_iff.mp h _).mpr hv
                  exact B.frobenius_bijective.injective heq ▸ hw⟩
  exact (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq f f₂).mpr
    fun x ↦ if hx : x = σ.hom b then hx ▸ (hlat h₁).trans (hlat h₂).symm
      else (h₁.1 x hx).trans (h₂.1 x hx).symm

/-- A forward modification followed by its inverse at `σ⁻¹ a` recovers the original connection. -/
theorem RegularizesOn.existsUnique_mapIso_inverseRegularizesAt
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}
    (he : RegularizesOn e {a}) (hf : InverseRegularizesAt f (σ.inv a))
    (hreg : σ.inv a ∉ A.singularSupport) (ha : σ.hom a ≠ a) :
    ∃! φ : A ≅ C, (toWithRationalHom σ).mapIso φ = e ≪≫ f := by
  simpa using (he.inverseRegularizesAt_symm hreg).existsUnique_mapIso hf
    (by rw [Scheme.inv_hom_apply]; exact (inv_ne_self ha).symm)

/-- An inverse modification at `b` followed by the forward one at `σ b` recovers the original. -/
theorem InverseRegularizesAt.existsUnique_mapIso_regularizesOn
    {e : (toWithRationalHom σ).obj C ≅ (toWithRationalHom σ).obj D}
    (hf : InverseRegularizesAt f b) (he : RegularizesOn e {σ.hom b})
    (hreg : σ.hom b ∉ B.singularSupport) (hb : σ.hom b ≠ b) :
    ∃! φ : B ≅ D, (toWithRationalHom σ).mapIso φ = f ≪≫ e := by
  simpa using (hf.regularizesOn_symm hreg).existsUnique_mapIso_singleton he (hom_hom_ne_self hb)

private theorem InverseRegularizesAt.covBy_apply_both (hf : InverseRegularizesAt f b)
    (hb : b ∈ B.singularSupport) (hreg : σ.hom b ∉ B.singularSupport) :
    (B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b ↔
      C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b)) ∧
    (modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b ↔
      modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b)) := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ hb)
  have hinv := hf.regularizesOn_symm hreg
  have hlat := hinv.modifiedLattice_eq_of_notMem (Set.mem_singleton _)
    (Set.notMem_singleton_iff.mpr (hom_hom_ne_self hne))
  have hpre := ((regularizesOn_def f.symm {σ.hom b}).mp hinv).1 b
    (Set.notMem_singleton_iff.mpr hne.symm)
  obtain ⟨h1, h2⟩ := covBy_iff_of_iso f.symm b
  rw [hpre, hlat, ← ((frobMap_localLattice C b).trans hf.2)] at h1 h2
  exact ⟨h1.trans (frobMap_covBy_iff C b _ _), h2.trans (frobMap_covBy_iff C b _ _)⟩

/-- An inverse modification at a simple zero `b` moves it to `σ b`. -/
theorem InverseRegularizesAt.covBy_connectionIso_apply (hf : InverseRegularizesAt f b)
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b) :=
  (hf.covBy_apply_both (mem_ss_of_covBy (Or.inl hz)) hreg).1.mp hz

/-- An inverse modification at a simple pole `b` moves it to `σ b`. -/
theorem InverseRegularizesAt.connectionIso_covBy_apply (hf : InverseRegularizesAt f b)
    (hp : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b) :=
  (hf.covBy_apply_both (mem_ss_of_covBy (Or.inr hp)) hreg).2.mp hp

/-- An inverse modification at a simple zero `b` decreases degree by `deg (σ b)`. -/
theorem InverseRegularizesAt.degree_sub_degree_eq_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesAt f b)
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hreg : σ.hom b ∉ B.singularSupport) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle = -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ mem_ss_of_covBy (Or.inl hz))
  have := (show RegularizesOn f.symm {(p : X)} by simpa only [hp] using hf.regularizesOn_symm hreg)
    |>.degree_sub_degree_eq_of_covBy k hd (hp ▸ hom_hom_ne_self hne)
      (hp ▸ hf.covBy_connectionIso_apply hz hreg); omega

/-- An inverse modification at a simple pole `b` increases degree by `deg (σ b)`. -/
theorem InverseRegularizesAt.degree_sub_degree_eq_of_covBy_symm (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesAt f b)
    (hpole : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hreg : σ.hom b ∉ B.singularSupport) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle = (X ↘ Spec (.of k)).residueDegree p := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ mem_ss_of_covBy (Or.inr hpole))
  have := (show RegularizesOn f.symm {(p : X)} by simpa only [hp] using hf.regularizesOn_symm hreg)
    |>.degree_sub_degree_eq_of_covBy_symm k hd (hp ▸ hom_hom_ne_self hne)
      (hp ▸ hf.connectionIso_covBy_apply hpole hreg); omega

end Inverse

/-! ### Finite disjoint compositions -/

/-- A finite set `s` disjoint from `σ⁻¹(s)` with nonsingular predecessors can be regularized,
moving all singularities in `s` to `σ⁻¹(s)`. -/
theorem exists_regularizesOn_disjoint [NoetherianSpace X] (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (s : Finset X)
    (hdisj : Disjoint (s : Set X) (σ.inv '' (s : Set X)))
    (hreg : ∀ a ∈ s, σ.inv a ∉ A.singularSupport) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e (s : Set X) ∧
      B.singularSupport = (A.singularSupport \ (s : Set X)) ∪
        σ.inv '' (A.singularSupport ∩ (s : Set X)) := by
  have hno_succ : ∀ x ∈ (s : Set X), σ.hom x ∉ (s : Set X) := fun x hx hsx ↦
    Set.disjoint_left.mp hdisj hx ⟨σ.hom x, hsx, Scheme.hom_inv_apply σ x⟩
  obtain ⟨B, e, he⟩ := A.exists_regularizesOn hX (s : Set X) s.finite_toSet
    (fun t ht ⟨x, hx⟩ ↦ ⟨x, hx, fun h ↦ hno_succ x (ht hx) (ht h)⟩)
  have hs := A.singularSupport_modify (WithRationalHom.fiberIso e) (S := (s : Set X))
    (fun x _ hmem ↦ by rw [← Scheme.hom_inv_apply σ x]; exact hreg (σ.hom x) hmem.2)
    (fun x hx ↦ he.modifiedLattice_eq_of_notMem hx (hno_succ x hx))
    (fun x hx ↦ ((regularizesOn_def e (s : Set X)).mp he).1 x hx)
  rw [modify_fiberIso] at hs
  have hpre : σ.hom ⁻¹' (A.singularSupport ∩ (s : Set X)) =
      σ.inv '' (A.singularSupport ∩ (s : Set X)) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨σ.hom x, hx, Scheme.hom_inv_apply σ x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa only [Set.mem_preimage, Scheme.inv_hom_apply] using hy⟩
  exact ⟨B, e, he, hpre ▸ hs⟩

/-- On `s` disjoint from `σ⁻¹(s)` with nonsingular predecessors, regularizing `s` moves every
simple zero and simple pole in `s` to `σ⁻¹(s)`. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply_of_disjoint
    {A B : RationalDifferenceConnection σ}
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {s : Set X}
    (he : RegularizesOn e s) (hdisj : Disjoint s (σ.inv '' s))
    {a : X} (ha : a ∈ s) (hreg : σ.inv a ∉ A.singularSupport) :
    (A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ↔
      B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a)) ∧
    (modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a ↔
      modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a)) := by
  have hns : σ.hom a ∉ s := fun h ↦
    Set.disjoint_left.mp hdisj ha ⟨σ.hom a, h, Scheme.hom_inv_apply σ a⟩
  have his : σ.inv a ∉ s := fun h ↦ Set.disjoint_right.mp hdisj ⟨a, ha, rfl⟩ h
  generalize hb : σ.inv a = b at hreg his ⊢
  have hab : a = σ.hom b := (Scheme.inv_hom_apply σ a).symm.trans (congrArg σ.hom hb); subst hab
  exact he.covBy_apply_of_hom ha hns his hreg

end RationalDifferenceConnection

end TauCeti.AlgebraicGeometry
