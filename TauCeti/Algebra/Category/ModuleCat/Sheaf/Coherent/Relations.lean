/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Sheaves of modules whose relations are of finite type

Let `R` be a sheaf of commutative rings on a topological space `X` and `M` a sheaf of `R`-modules.
Finitely many sections `s i` of `M` over an open `U` have a sheaf of relations: the kernel of the
morphism `Rᴵ ⟶ M` over `U` which they define. This file studies the condition that all these
sheaves of relations are of finite type, which is the second half of the definition of a coherent
sheaf of modules.

The sheaf of relations is handled through its stalks. At `y ∈ U` its stalk is the submodule
`TauCeti.SheafOfModules.germRelations s y` of `R_yᴵ` consisting of the relations between the germs
of the `s i`. The sheaf of relations is of finite type near `x` when finitely many sections of `Rᴵ`
over a neighbourhood `V` of `x` span these submodules at every point of `V`, which is the condition
`TauCeti.SheafOfModules.IsFinitelySpannedNear`.

## Main declarations

* `SheafOfModules.HasFiniteTypeRelations`: the relations between any finitely many sections of `M`
  are of finite type.
* `SheafOfModules.HasFiniteTypeRelations.of_mono`: the condition passes to subsheaves.
* `SheafOfModules.IsFiniteType.of_exact_of_mono`: the kernel of a morphism from a sheaf of finite
  type to one with relations of finite type is of finite type.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, §§12-13.
* [The Stacks Project, Tag 01BU](https://stacks.math.columbia.edu/tag/01BU).
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

open PresheafOfModules (stalkMapCommRing stalkMapCommRing_germ)

universe u

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {M M' : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} {U V : Opens X} {x : X}
  {I J : Type*}

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

section FinitelySpanned

variable {N : ∀ y ∈ U, Submodule ↑(TopCat.Presheaf.stalk R.obj y)
    (I → ↑(TopCat.Presheaf.stalk R.obj y))}

/-- A family of submodules `N y` of the stalks of `Rᴵ`, for `y` in an open `U`, is *finitely spanned
near `x`* if there are finitely many sections of `Rᴵ` over a neighbourhood `V ⊆ U` of `x` whose
germs span `N y` for every `y ∈ V`. -/
def IsFinitelySpannedNear (N : ∀ y ∈ U, Submodule ↑(TopCat.Presheaf.stalk R.obj y)
    (I → ↑(TopCat.Presheaf.stalk R.obj y))) (x : X) : Prop :=
  ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧ ∃ (n : ℕ) (r : Fin n → I → R.obj.obj (op V)),
    ∀ y (hy : y ∈ V), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun j i ↦ germ R.obj V y hy (r j i)) = N y (hVU hy)

/-- Being finitely spanned near `x`, unfolded. -/
theorem isFinitelySpannedNear_iff : IsFinitelySpannedNear N x ↔
    ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧ ∃ (n : ℕ) (r : Fin n → I → R.obj.obj (op V)),
      ∀ y (hy : y ∈ V), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
        (Set.range fun j i ↦ germ R.obj V y hy (r j i)) = N y (hVU hy) :=
  Iff.rfl

/-- The spanning sections may be indexed by any finite type. -/
theorem IsFinitelySpannedNear.of_span [Finite J] (hVU : V ≤ U) (hx : x ∈ V)
    (r : J → I → R.obj.obj (op V))
    (h : ∀ y (hy : y ∈ V), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun j i ↦ germ R.obj V y hy (r j i)) = N y (hVU hy)) :
    IsFinitelySpannedNear N x := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  refine ⟨V, hVU, hx, n, r ∘ e.symm, fun y hy ↦ (congrArg _ ?_).trans (h y hy)⟩
  exact e.symm.surjective.range_comp fun j i ↦ germ R.obj V y hy (r j i)

/-- If the family `N` is, over `V`, the image of a family `N'` finitely spanned near `x` under the
linear maps with matrix `r`, then `N` is finitely spanned near `x`. The germs `ρ` of the matrix `r`
are given separately so that they can be prescribed in a convenient form. -/
theorem IsFinitelySpannedNear.of_eq_map [Fintype J] {N' : ∀ y ∈ V,
    Submodule ↑(TopCat.Presheaf.stalk R.obj y) (J → ↑(TopCat.Presheaf.stalk R.obj y))}
    (h' : IsFinitelySpannedNear N' x) (hVU : V ≤ U) (r : J → I → R.obj.obj (op V))
    (ρ : ∀ y ∈ V, J → I → ↑(TopCat.Presheaf.stalk R.obj y))
    (hρ : ∀ y (hy : y ∈ V) j i, germ R.obj V y hy (r j i) = ρ y hy j i)
    (h : ∀ y (hy : y ∈ V), N y (hVU hy) = (N' y hy).map (Fintype.linearCombination _ (ρ y hy))) :
    IsFinitelySpannedNear N x := by
  obtain ⟨W, hWV, hxW, n, q, hq⟩ := h'
  refine ⟨W, hWV.trans hVU, hxW, n,
    fun l i ↦ ∑ j, q l j * R.obj.map (homOfLE hWV).op (r j i), fun y hy ↦ ?_⟩
  rw [h y (hWV hy), ← hq y hy, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext l i
  refine (germ_sum_mul_map R.obj (homOfLE hWV) hy (q l) fun j ↦ r j i).trans ?_
  simp [Fintype.linearCombination_apply, hρ y (hWV hy)]

/-- The germs of the coordinates of a standard basis vector of `R(U)ᴵ`. -/
private theorem germ_pi_single [DecidableEq I] (hx : x ∈ U) (i k : I) :
    germ R.obj U x hx ((Pi.single i 1 : I → R.obj.obj (op U)) k) =
      (Pi.single i 1 : I → ↑(TopCat.Presheaf.stalk R.obj x)) k := by
  obtain rfl | h := eq_or_ne k i <;> simp [*]

/-- If `N` consists, over `V`, of the first components of a family `N'` of submodules of the stalks
of `Rᴵ ⊕ Rᴶ` which is finitely spanned near `x`, then `N` is finitely spanned near `x`. -/
theorem IsFinitelySpannedNear.of_eq_map_fst [Fintype I] [DecidableEq I] [Fintype J]
    {N' : ∀ y ∈ V, Submodule ↑(TopCat.Presheaf.stalk R.obj y)
      (I ⊕ J → ↑(TopCat.Presheaf.stalk R.obj y))}
    (h' : IsFinitelySpannedNear N' x) (hVU : V ≤ U)
    (h : ∀ y (hy : y ∈ V), N y (hVU hy) = (N' y hy).map (Fintype.linearCombination _
      (Sum.elim (fun i ↦ Pi.single i 1) fun _ : J ↦ 0))) :
    IsFinitelySpannedNear N x := by
  refine h'.of_eq_map hVU (Sum.elim (fun i ↦ Pi.single i 1) fun _ ↦ 0) _ ?_ h
  rintro y hy (j | _) i
  · exact germ_pi_single hy j i
  · exact map_zero _

end FinitelySpanned

section Relations

variable [Fintype I]

/-- The relations between the germs at `y` of finitely many sections `s i` of `M` over `U`: the
stalk at `y` of the kernel of the morphism `Rᴵ ⟶ M` over `U` defined by `s`. -/
def germRelations (s : I → M.val.obj (op U)) (y : X) (hy : y ∈ U) :
    Submodule ↑(TopCat.Presheaf.stalk R.obj y) (I → ↑(TopCat.Presheaf.stalk R.obj y)) :=
  LinearMap.ker (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj y)
    fun i ↦ germ M.val.presheaf U y hy (s i))

/-- The relations between germs are the kernel of the linear combination map of the germs. -/
theorem germRelations_def (s : I → M.val.obj (op U)) (hx : x ∈ U) :
    germRelations s x hx = LinearMap.ker (Fintype.linearCombination
      ↑(TopCat.Presheaf.stalk R.obj x) fun i ↦ germ M.val.presheaf U x hx (s i)) :=
  (rfl)

/-- Membership in `germRelations`: the linear combination of the germs vanishes. -/
@[simp]
theorem mem_germRelations_iff {s : I → M.val.obj (op U)} {hx : x ∈ U}
    {c : I → ↑(TopCat.Presheaf.stalk R.obj x)} : c ∈ germRelations s x hx ↔
      Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj x)
        (fun i ↦ germ M.val.presheaf U x hx (s i)) c = 0 := by
  rw [germRelations_def, LinearMap.mem_ker]

/-- The relations between the images of sections under `f : M ⟶ M'` are the combinations of their
germs killed by the stalk map of `f`. -/
theorem germRelations_app (f : M ⟶ M') (s : I → M.val.obj (op U)) (hx : x ∈ U) :
    germRelations (fun i ↦ f.val.app (op U) (s i)) x hx = LinearMap.ker
      (stalkMapCommRing (S := R.obj) x f.val ∘ₗ
        Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj x)
          fun i ↦ germ M.val.presheaf U x hx (s i)) :=
  (congrArg (fun v ↦ LinearMap.ker (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj x) v))
    (funext fun i ↦ (stalkMapCommRing_germ (S := R.obj) x f.val U hx (s i)).symm)).trans
      (congrArg LinearMap.ker (LinearMap.comp_fintypeLinearCombination _ _).symm)

/-- A monomorphism does not change the relations between sections. -/
@[simp]
theorem germRelations_app_of_mono (f : M ⟶ M') [Mono f] (s : I → M.val.obj (op U)) (hx : x ∈ U) :
    germRelations (fun i ↦ f.val.app (op U) (s i)) x hx = germRelations s x hx := by
  rw [germRelations_app, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr
    ((mono_iff_forall_injective_stalkMapCommRing f).mp inferInstance x))]
  exact (germRelations_def s hx).symm

/-- Restricting sections to a smaller open does not change the relations between their germs. -/
@[simp]
theorem germRelations_map (f : V ⟶ U) (s : I → M.val.obj (op U)) (hx : x ∈ V) :
    germRelations (fun i ↦ M.val.map f.op (s i)) x hx = germRelations s x (f.le hx) :=
  congrArg (fun v ↦ LinearMap.ker (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj x) v))
    (funext fun i ↦ germ_res_apply M.val.presheaf f x hx (s i))

/-- A combination of the sections `s k` vanishes if and only if the germs of its coefficients at
every point are a relation between the germs of the `s k`. -/
theorem sum_smul_map_eq_zero_iff (s : I → M.val.obj (op U)) (f : V ⟶ U)
    (a : I → R.obj.obj (op V)) :
    ∑ k, a k • M.val.map f.op (s k) = 0 ↔
      ∀ y (hy : y ∈ V), (fun k ↦ germ R.obj V y hy (a k)) ∈ germRelations s y (f.le hy) := by
  have h (y : X) (hy : y ∈ V) := PresheafOfModules.germ_sum_smul_map (S := R.obj) y M.val f hy a s
  simp only [mem_germRelations_iff]
  refine ⟨fun h0 y hy ↦ ?_, fun H ↦ ?_⟩
  · exact (h y hy).symm.trans ((congrArg (germ M.val.presheaf V y hy) h0).trans (map_zero _))
  · refine TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ V _ _ fun y hy ↦ ?_
    exact (h y hy).trans (Eq.trans (H y hy) (map_zero _).symm)

/-- Relations between germs spread out: a relation `c` between the germs at `x` of the sections
`s i` is the germ of a family `c'` of sections of `R` near `x` whose germs are relations between the
germs of the `s i` at every point. By `sum_smul_map_eq_zero_iff`, `c'` is a relation between
sections. -/
theorem exists_germ_eq_and_forall_mem_germRelations (s : I → M.val.obj (op U)) (f : V ⟶ U)
    (hx : x ∈ V) {c : I → ↑(TopCat.Presheaf.stalk R.obj x)}
    (hc : c ∈ germRelations s x (f.le hx)) :
    ∃ (W : Opens X) (hWV : W ≤ V) (hxW : x ∈ W) (c' : I → R.obj.obj (op W)),
      (fun i ↦ germ R.obj W x hxW (c' i)) = c ∧
        ∀ y (hy : y ∈ W), (fun i ↦ germ R.obj W y hy (c' i)) ∈
          germRelations s y (f.le (hWV hy)) := by
  obtain ⟨W, hWV, hxW, c', hc'⟩ := exists_le_germ_eq_family R.obj c hx
  obtain rfl := funext hc'
  have h {y : X} (hy : y ∈ W) := PresheafOfModules.germ_sum_smul_map (S := R.obj) y M.val
    (homOfLE hWV ≫ f) hy c' s
  obtain ⟨W', hW', _, hxW', H⟩ := exists_forall_germ_eq_family M.val.presheaf hxW hxW
    (fun _ : Unit ↦ ∑ i, c' i • M.val.map (homOfLE hWV ≫ f).op (s i)) (fun _ ↦ 0)
    fun _ ↦ (h hxW).trans ((mem_germRelations_iff.mp hc).trans (map_zero _).symm)
  refine ⟨W', hW'.trans hWV, hxW', fun i ↦ R.obj.map (homOfLE hW').op (c' i),
    funext fun i ↦ germ_res_apply R.obj (homOfLE hW') x hxW' _, fun y hy ↦ ?_⟩
  simp only [germ_res_apply, mem_germRelations_iff]
  exact (h (hW' hy)).symm.trans ((H y hy ()).trans (map_zero _))

/-- Whether the relations between finitely many sections are finitely spanned near `x` can be
checked after reindexing the sections along an equivalence. -/
theorem IsFinitelySpannedNear.of_comp_equiv [Fintype J] (e : J ≃ I) {s : I → M.val.obj (op U)}
    (h : IsFinitelySpannedNear (germRelations (s ∘ e)) x) :
    IsFinitelySpannedNear (germRelations s) x := by
  classical
  exact h.of_eq_map le_rfl (fun j ↦ Pi.single (e j) 1) _ (fun y hy j ↦ germ_pi_single hy (e j))
    fun y hy ↦ Fintype.ker_linearCombination_eq_map_comp_equiv e _

end Relations

end TauCeti.SheafOfModules

namespace SheafOfModules

open TauCeti.SheafOfModules

variable (M) in
/-- The relations between any finitely many sections of `M` over any open set are of finite type:
near each point they are spanned, on stalks, by finitely many relations with coefficients in
sections of `R`. A sheaf of modules of finite type with this property is a coherent sheaf. -/
class HasFiniteTypeRelations : Prop where
  /-- The relations between the members of a finite family of sections are finitely spanned. See
  `isFinitelySpannedNear_germRelations` for a family indexed by any finite type. -/
  isFinitelySpannedNear_fin ⦃U : Opens X⦄ ⦃n : ℕ⦄ (s : Fin n → M.val.obj (op U)) ⦃x : X⦄
    (hx : x ∈ U) : IsFinitelySpannedNear (germRelations s) x

/-- The relations between finitely many sections of a sheaf of modules with relations of finite type
are finitely spanned near every point. -/
theorem _root_.TauCeti.SheafOfModules.isFinitelySpannedNear_germRelations
    [M.HasFiniteTypeRelations] [Fintype I] (s : I → M.val.obj (op U)) (hx : x ∈ U) :
    IsFinitelySpannedNear (germRelations s) x :=
  .of_comp_equiv (Fintype.equivFin I).symm (HasFiniteTypeRelations.isFinitelySpannedNear_fin _ hx)

/-- A subsheaf of a sheaf of modules with relations of finite type has relations of finite type. -/
theorem HasFiniteTypeRelations.of_mono (f : M ⟶ M') [Mono f] [M'.HasFiniteTypeRelations] :
    M.HasFiniteTypeRelations where
  isFinitelySpannedNear_fin U n s x hx := by
    have h := isFinitelySpannedNear_germRelations (fun i ↦ f.val.app (op U) (s i)) hx
    rwa [show germRelations (fun i ↦ f.val.app (op U) (s i)) = germRelations s from
      funext₂ fun y hy ↦ germRelations_app_of_mono f s hy] at h

section Exact

variable {S : ShortComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))}

/-- Let `M₁ ⟶ M₂ ⟶ M₃` be exact and let the `r j` span the relations between the images in `M₃` of
sections `s i` of `M₂`. Then near every point the combinations `∑ i, r j i • s i` come from
sections of `M₁`. -/
theorem _root_.TauCeti.SheafOfModules.exists_forall_stalkMapCommRing_germ_eq_linearCombination
    (hS : S.Exact) [Fintype I] [Finite J]
    {s : I → S.X₂.val.obj (op U)} (hVU : V ≤ U) (hx : x ∈ V) {r : J → I → R.obj.obj (op V)}
    (hr : ∀ y (hy : y ∈ V), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun j i ↦ germ R.obj V y hy (r j i)) =
        germRelations (fun i ↦ S.g.val.app (op U) (s i)) y (hVU hy)) :
    ∃ (W : Opens X) (hWV : W ≤ V) (_ : x ∈ W) (a : J → S.X₁.val.obj (op W)),
      ∀ y (hy : y ∈ W) j,
        stalkMapCommRing (S := R.obj) y S.f.val (germ S.X₁.val.presheaf W y hy (a j)) =
          Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj y)
            (fun i ↦ germ S.X₂.val.presheaf U y (hVU (hWV hy)) (s i))
            fun i ↦ germ R.obj V y (hWV hy) (r j i) := by
  have hm (j : J) : ∃ m : S.X₂.val.obj (op V), ∀ y (hy : y ∈ V),
      germ S.X₂.val.presheaf V y hy m = Fintype.linearCombination
        ↑(TopCat.Presheaf.stalk R.obj y) (fun i ↦ germ S.X₂.val.presheaf U y (hVU hy) (s i))
        fun i ↦ germ R.obj V y hy (r j i) :=
    ⟨_, fun y hy ↦ PresheafOfModules.germ_sum_smul_map (S := R.obj) y S.X₂.val (homOfLE hVU) hy
      (r j) s⟩
  choose m hm using hm
  obtain ⟨W, hWV, hxW, a, ha⟩ := PresheafOfModules.exists_forall_stalkMapCommRing_germ_eq
    (S := R.obj) x S.f.val hx m fun j ↦ by
      refine (exact_stalkMapCommRing_of_exact hS x _).mp ?_
      have h := (hr x hx).trans (germRelations_app S.g s (hVU hx)) ▸
        Submodule.subset_span (Set.mem_range_self j)
      exact (congrArg _ (hm j x hx)).trans h
  exact ⟨W, hWV, hxW, a, fun y hy j ↦ (ha y hy j).trans (hm j y (hWV hy))⟩

/-- In an exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃` with `M₂` of finite type and `M₃` with relations of
finite type, `M₁` is of finite type. -/
theorem IsFiniteType.of_exact_of_mono (hS : S.Exact) [Mono S.f] [h₂ : S.X₂.IsFiniteType]
    [S.X₃.HasFiniteTypeRelations] : S.X₁.IsFiniteType := by
  refine isFiniteType_iff_exists_span_germ_eq_top.mpr fun x ↦ ?_
  obtain ⟨U, hx, n, s, hs⟩ := isFiniteType_iff_exists_span_germ_eq_top.mp h₂ x
  obtain ⟨V, hVU, hxV, m, r, hr⟩ :=
    isFinitelySpannedNear_germRelations (fun i ↦ S.g.val.app (op U) (s i)) hx
  obtain ⟨W, hWV, hxW, a, ha⟩ :=
    exists_forall_stalkMapCommRing_germ_eq_linearCombination hS hVU hxV hr
  refine ⟨W, hxW, m, a, fun y hy ↦ ?_⟩
  refine (exact_stalkMapCommRing_of_exact hS y).span_range_eq_top_of_injective
    ((mono_iff_forall_injective_stalkMapCommRing S.f).mp inferInstance y) (hs y (hVU (hWV hy)))
    ((hr y (hWV hy)).trans ((germRelations_app _ _ _).trans
      (congrArg LinearMap.ker (LinearMap.comp_fintypeLinearCombination _ _)))) (ha y hy)

end Exact

end SheafOfModules

end
