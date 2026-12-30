/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology.Comap
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map
public import TauCeti.GroupTheory.GroupExtension.Pullback
import TauCeti.GroupTheory.GroupExtension.Over
import Mathlib.Tactic.Group

/-!
# Homomorphisms of extensions over a homomorphism of quotients

Let `S` be an extension of `H` by an abelian group `M`, let `T` be an extension of `G` by an abelian
group `N`, and let `q : H →* G`. Let `f : M →* N` be equivariant for the action of `H` on `N`
through `q`. This file answers when there is a homomorphism of extensions

```text
1 → M → E  → H → 1
    ↓f  ↓φ   ↓q
1 → N → E' → G → 1
```

and how many there are. It exists exactly when the image of the class of `S` in `H²(H, N)` under `f`
is the pullback along `q` of the class of `T`. If `H¹(H, N) = 0`, then any two such homomorphisms
are conjugate by an element of `N`.

## Main results

* `TauCeti.GroupExtension.exists_hom_over_iff_map_cohomologyClass_eq`: the criterion for existence.
* `GroupExtension.InducesAction.exists_conj_of_comp_inl_eq`: uniqueness up to conjugation by the
  kernel.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIII, §§1–2.
-/

public section

open groupCohomology

namespace GroupExtension

section Lift

variable {G H M N E E' : Type*} [Group G] [Group H] [Group M] [Group N] [Group E] [Group E']
  {S : GroupExtension M E H} {T : GroupExtension N E' G} (q : H →* G)

/-- The homomorphism to the pullback of `T` along `q` given by a homomorphism to `T` over `q`. -/
private def toPullback (φ : E →* E') (hφ : T.rightHom.comp φ = q.comp S.rightHom) :
    E →* T.pullbackSubgroup q :=
  (S.rightHom.prod φ).codRestrict _ fun x ↦
    (T.mem_pullbackSubgroup q).2 (DFunLike.congr_fun hφ x).symm

private theorem coe_toPullback (φ : E →* E') (hφ : T.rightHom.comp φ = q.comp S.rightHom) (x : E) :
    (toPullback q φ hφ x : H × E') = (S.rightHom x, φ x) :=
  rfl

private theorem rightHom_comp_toPullback (φ : E →* E')
    (hφ : T.rightHom.comp φ = q.comp S.rightHom) :
    (T.pullback q).rightHom.comp (toPullback q φ hφ) = S.rightHom :=
  MonoidHom.ext fun x ↦ by
    rw [MonoidHom.comp_apply, pullback_rightHom_apply, coe_toPullback]

private theorem toPullback_comp_inl (φ : E →* E') (hφ : T.rightHom.comp φ = q.comp S.rightHom)
    {f : M →* N} (hf : φ.comp S.inl = T.inl.comp f) :
    (toPullback q φ hφ).comp S.inl = (T.pullback q).inl.comp f := by
  refine MonoidHom.ext fun m ↦ Subtype.ext ?_
  rw [MonoidHom.comp_apply, coe_toPullback, MonoidHom.comp_apply, coe_pullback_inl, S.rightHom_inl]
  exact Prod.ext rfl (DFunLike.congr_fun hf m)

end Lift

end GroupExtension

namespace TauCeti.GroupExtension

open _root_.GroupExtension

variable {G H M N : Type} [Group G] [Group H] [CommGroup M] [CommGroup N]
  [MulDistribMulAction H M] [MulDistribMulAction G N] [MulDistribMulAction H N]
  {E E' : Type*} [Group E] [Group E'] {S : GroupExtension M E H} {T : GroupExtension N E' G}

/-- **Existence of a homomorphism of extensions over `q : H →* G`.** Let `H` act on the kernel `N`
of `T` through `q`. A homomorphism `E →* E'` over `q` that restricts to `f` on the kernels exists
exactly when the image of the class of `S` under `f` is the pullback of the class of `T` along
`q`. -/
theorem exists_hom_over_iff_map_cohomologyClass_eq (q : H →* G)
    (hq : ∀ (h : H) (n : N), h • n = q h • n) (f : M →*[H] N)
    (σ : S.Section) (τ : T.Section) (hσ : σ 1 = 1) (hτ : τ 1 = 1)
    (hS : S.InducesAction) (hT : T.InducesAction) :
    (∃ φ : E →* E', φ.comp S.inl = T.inl.comp f.toMonoidHom ∧
        T.rightHom.comp φ = q.comp S.rightHom) ↔
      groupCohomology.map (MonoidHom.id H) f.toRepHom 2 (factorSet σ hσ hS).cohomologyClass =
        groupCohomology.map q (Rep.resOfMulDistribMulActionHom q hq) 2
          (factorSet τ hτ hT).cohomologyClass := by
  -- Compare with the twisted product of the pullback of the factor set of `τ`.
  let β := (factorSet τ hτ hT).comap q hq
  let ψ : β.Extension →* E' := ofFactorSetComapHom τ hτ hT q hq
  have hψi : ψ.comp β.groupExtension.inl = T.inl := by
    rw [FactorSet.groupExtension_inl]
    exact ofFactorSetComapHom_comp_inl τ hτ hT q hq
  have hψr : T.rightHom.comp ψ = q.comp β.groupExtension.rightHom := by
    rw [FactorSet.groupExtension_rightHom]
    exact rightHom_comp_ofFactorSetComapHom τ hτ hT q hq
  rw [← FactorSet.cohomologyClass_comap q hq,
    ← cohomologyClass_factorSet_groupExtension β β.canonicalSection β.canonicalSection_one,
    ← exists_hom_iff_map_cohomologyClass_eq f σ β.canonicalSection hσ _ hS
      β.inducesAction_groupExtension]
  constructor
  · rintro ⟨φ, hi, hr⟩
    -- The twisted product is the pullback of `T` along `q`, to which `φ` lifts.
    let e := T.equivPullback q β.groupExtension ψ (MulEquiv.refl N) hψi hψr
    refine ⟨e.symm.toMulEquiv.toMonoidHom.comp (toPullback q φ hr), ?_, ?_⟩
    · rw [MonoidHom.comp_assoc, toPullback_comp_inl q φ hr hi]
      refine MonoidHom.ext fun m ↦ ?_
      have := e.symm.map_inl (f m)
      rwa [relabelKer_inl] at this
    · rw [← rightHom_comp_toPullback q φ hr]
      refine MonoidHom.ext fun x ↦ ?_
      have := e.symm.rightHom_map (toPullback q φ hr x)
      rwa [relabelKer_rightHom] at this
  · rintro ⟨φ, hi, hr⟩
    refine ⟨ψ.comp φ, ?_, ?_⟩
    · rw [MonoidHom.comp_assoc, hi, ← MonoidHom.comp_assoc, hψi]
    · rw [← MonoidHom.comp_assoc, hψr, MonoidHom.comp_assoc, hr]

/-- **Uniqueness of a homomorphism of extensions over `q : H →* G`, up to conjugation.** Let `H` act
on the kernel `N` of `T` through `q` and assume `H¹(H, N) = 0`. Then two homomorphisms over `q` with
the same restriction to the kernel are conjugate by an element of `N`. -/
theorem _root_.GroupExtension.InducesAction.exists_conj_of_comp_inl_eq
    {M : Type*} [Group M] {S : GroupExtension M E H} (hT : T.InducesAction) (q : H →* G)
    (hq : ∀ (h : H) (n : N), h • n = q h • n)
    [Subsingleton (groupCohomology (Rep.ofMulDistribMulAction H N) 1)] (φ φ' : E →* E')
    (hφ : φ.comp S.inl = φ'.comp S.inl) (hr : T.rightHom.comp φ = q.comp S.rightHom)
    (hr' : T.rightHom.comp φ' = q.comp S.rightHom) :
    ∃ n : N, ∀ x, φ' x = T.inl n * φ x * (T.inl n)⁻¹ := by
  -- The two lifts to the pullback of `T` along `q` differ by a cocycle `u`, which is a coboundary.
  obtain ⟨⟨u, hu⟩, h, -⟩ := (hT.pullback_of_smul_eq q hq).exists_unique_cocycle_of_comp_inl_eq
    (S := S) (toPullback q φ hr) (toPullback q φ' hr')
    (by
      refine MonoidHom.ext fun m ↦ Subtype.ext (Prod.ext rfl ?_)
      exact DFunLike.congr_fun hφ m)
    (rightHom_comp_toPullback q φ hr) (rightHom_comp_toPullback q φ' hr')
  obtain ⟨n, hn⟩ : IsMulCoboundary₁ u :=
    isMulCoboundary₁_of_mem_coboundaries₁ _ <|
      (H1π_eq_zero_iff (cocyclesOfIsMulCocycle₁ hu)).1 (Subsingleton.elim _ _)
  refine ⟨n⁻¹, fun x ↦ ?_⟩
  have hx : φ' x = T.inl (u (S.rightHom x)) * φ x := by
    simpa [coe_toPullback] using congrArg (fun y : T.pullbackSubgroup q ↦ (y : H × E').2) (h x)
  have hT' : T.inl (S.rightHom x • n) = φ x * T.inl n * (φ x)⁻¹ := by
    rw [hq, ← MonoidHom.comp_apply, ← hr, MonoidHom.comp_apply, ← inducesAction_iff.1 hT,
      inl_conjAct_comm]
  rw [hx, ← hn, div_eq_mul_inv, mul_comm, map_mul, hT', map_inv]
  group

end TauCeti.GroupExtension
