/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# Pulling a group extension back along a homomorphism

For an extension `1 → N → E → Q → 1` and a homomorphism `q : G →* Q`, the fibre product
`G ×_Q E = {(g, e) | q g = π e}` is an extension of `G` by the same kernel `N`
(`GroupExtension.pullback`). Its splittings are exactly the lifts of `q` through `E`
(`GroupExtension.pullbackSplittingEquiv`), so the pullback turns the question whether `q` lifts
into the question whether an extension of `G` splits. If `S` is central, so is its pullback
(`GroupExtension.range_pullback_inl_le_center`).

## Main definitions

* `GroupExtension.pullbackSubgroup S q`: the fibre product of `q` and `S.rightHom`, a subgroup of
  `G × E`.
* `GroupExtension.pullback S q`: the pulled-back extension `1 → N → G ×_Q E → G → 1`.
* `GroupExtension.pullbackSnd S q`: the projection of the fibre product to `E`, covering `q`.
* `GroupExtension.pullbackLift S q a φ h`: the homomorphism `x ↦ (a x, φ x)` to the fibre product.
* `GroupExtension.pullbackSubgroupProdInl`: for a second extension `T` of `Q`, the inclusion of the
  product of the two kernels into the fibre product of the two projections.
* `GroupExtension.pullbackSectionComap`: a section of the pullback along `q`, read along
  `f : G' →* G`, as a section of the pullback along `q.comp f`.

## Main results

* `GroupExtension.pullback_hom_ext`: homomorphisms to the fibre product are determined by their two
  components, which gives the uniqueness of `GroupExtension.pullbackLift`.
* `GroupExtension.equivPullback`: a map of extensions inducing an isomorphism on kernels
  identifies its source with the pullback over its base.
* `GroupExtension.pullbackSplittingEquiv`: splittings of the pullback are the homomorphisms
  `ℓ : G →* E` with `S.rightHom ∘ ℓ = q`.
* `GroupExtension.Splitting.restrictOfPullback`: restriction of a splitting across a map of
  extensions identifying their kernels. It preserves kernel conjugacy.
* `GroupExtension.nonempty_splitting_pullback_iff`: the pullback splits exactly when `q` lifts.
* `GroupExtension.InducesAction.pullback`, `GroupExtension.InducesAction.pullback_of_smul_eq`: the
  pullback induces the action through `q`.
* `GroupExtension.range_pullback_inl_le_center`: the pullback of a central extension is central.
-/

public section

namespace GroupExtension

variable {N E Q G : Type*} [Group N] [Group E] [Group Q] [Group G]
  (S : GroupExtension N E Q) (q : G →* Q)

/-- The fibre product of `q : G →* Q` and the projection of the extension `S`, as the subgroup of
pairs `(g, e)` of `G × E` with `q g = S.rightHom e`: the equalizer of `q ∘ fst` and
`S.rightHom ∘ snd`. -/
def pullbackSubgroup : Subgroup (G × E) :=
  (q.comp (MonoidHom.fst G E)).eqLocus (S.rightHom.comp (MonoidHom.snd G E))

@[simp]
theorem mem_pullbackSubgroup {p : G × E} :
    p ∈ S.pullbackSubgroup q ↔ q p.1 = S.rightHom p.2 :=
  Iff.rfl

/-- **The pullback of an extension along a homomorphism.** For `q : G →* Q`, the extension
`1 → N → G ×_Q E → G → 1` whose kernel map is `n ↦ (1, S.inl n)` and whose projection is the first
coordinate. -/
def pullback : GroupExtension N (S.pullbackSubgroup q) G where
  inl :=
    { toFun n := ⟨(1, S.inl n), by simp [mem_pullbackSubgroup, rightHom_inl]⟩
      map_one' := by ext <;> simp
      map_mul' n n' := by ext <;> simp }
  rightHom := (MonoidHom.fst G E).comp (S.pullbackSubgroup q).subtype
  inl_injective n n' h :=
    S.inl_injective (congrArg (fun x : S.pullbackSubgroup q => (x : G × E).2) h)
  range_inl_eq_ker_rightHom := by
    ext ⟨⟨g, e⟩, hge⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.coe_comp, MonoidHom.coe_mk,
      OneHom.coe_mk, Subgroup.coe_subtype, Function.comp_apply, MonoidHom.coe_fst]
    constructor
    · rintro ⟨n, hn⟩
      exact (congrArg (fun x : S.pullbackSubgroup q => (x : G × E).1) hn).symm
    · rintro rfl
      have he : e ∈ S.rightHom.ker := by
        rw [MonoidHom.mem_ker, ← (S.mem_pullbackSubgroup q).1 hge, map_one]
      rw [← S.range_inl_eq_ker_rightHom] at he
      obtain ⟨n, rfl⟩ := he
      exact ⟨n, rfl⟩
  rightHom_surjective g := by
    obtain ⟨e, he⟩ := S.rightHom_surjective (q g)
    exact ⟨⟨(g, e), (S.mem_pullbackSubgroup q).2 he.symm⟩, rfl⟩

@[simp]
theorem coe_pullback_inl (n : N) : ((S.pullback q).inl n : G × E) = (1, S.inl n) :=
  (rfl)

@[simp]
theorem pullback_rightHom_apply (x : S.pullbackSubgroup q) :
    (S.pullback q).rightHom x = (x : G × E).1 :=
  (rfl)

/-- The projection of the fibre product to the middle group `E` of `S`. -/
def pullbackSnd : S.pullbackSubgroup q →* E :=
  (MonoidHom.snd G E).comp (S.pullbackSubgroup q).subtype

@[simp]
theorem pullbackSnd_apply (x : S.pullbackSubgroup q) : S.pullbackSnd q x = (x : G × E).2 :=
  (rfl)

/-- The projection to `E` covers `q`. -/
theorem rightHom_comp_pullbackSnd :
    S.rightHom.comp (S.pullbackSnd q) = q.comp (S.pullback q).rightHom := by
  ext x
  exact ((S.mem_pullbackSubgroup q).1 x.property).symm

/-- The projection to `E` restricts to the kernel map of `S` on the kernel. -/
theorem pullbackSnd_comp_inl : (S.pullbackSnd q).comp (S.pullback q).inl = S.inl := by
  ext n
  rfl

/-- Two homomorphisms to the fibre product agree if both of their components agree. -/
@[ext]
theorem pullback_hom_ext {H : Type*} [Group H] {ψ ψ' : H →* S.pullbackSubgroup q}
    (h : (S.pullback q).rightHom.comp ψ = (S.pullback q).rightHom.comp ψ')
    (h' : (S.pullbackSnd q).comp ψ = (S.pullbackSnd q).comp ψ') : ψ = ψ' :=
  MonoidHom.ext fun x ↦ Subtype.ext <| Prod.ext
    (by simpa only [MonoidHom.comp_apply, pullback_rightHom_apply] using DFunLike.congr_fun h x)
    (by simpa only [MonoidHom.comp_apply, pullbackSnd_apply] using DFunLike.congr_fun h' x)

section Lift

variable {H : Type*} [Group H] (a : H →* G) (φ : H →* E) (h : S.rightHom.comp φ = q.comp a)

/-- **The universal property of the pullback**: homomorphisms `a : H →* G` and `φ : H →* E` with
`S.rightHom ∘ φ = q ∘ a` give the homomorphism `x ↦ (a x, φ x)` to the fibre product. -/
def pullbackLift : H →* S.pullbackSubgroup q :=
  (a.prod φ).codRestrict _ fun x ↦
    (S.mem_pullbackSubgroup q).2 (DFunLike.congr_fun h x).symm

@[simp]
theorem coe_pullbackLift_apply (x : H) : (S.pullbackLift q a φ h x : G × E) = (a x, φ x) :=
  (rfl)

/-- The first component of `GroupExtension.pullbackLift`. -/
@[simp]
theorem pullback_rightHom_comp_pullbackLift :
    (S.pullback q).rightHom.comp (S.pullbackLift q a φ h) = a := by
  ext x
  simp

/-- The second component of `GroupExtension.pullbackLift`. -/
@[simp]
theorem pullbackSnd_comp_pullbackLift :
    (S.pullbackSnd q).comp (S.pullbackLift q a φ h) = φ := by
  ext x
  simp

/-- The lift of a morphism of extensions `φ` over `q` restricts to the same map on the kernels as
`φ`. -/
theorem pullbackLift_comp_inl {M : Type*} [Group M] {T : GroupExtension M H G}
    (h : S.rightHom.comp φ = q.comp T.rightHom) {f : M →* N} (hf : φ.comp T.inl = S.inl.comp f) :
    (S.pullbackLift q T.rightHom φ h).comp T.inl = (S.pullback q).inl.comp f := by
  ext m
  · simp
  · simpa using DFunLike.congr_fun hf m

end Lift

/-- For a second extension `T : GroupExtension N' E' Q`, the inclusion
`(n', n) ↦ (T.inl n', S.inl n)` of the product of the two kernels into the fibre product
`E' ×_Q E` of the two projections. -/
def pullbackSubgroupProdInl {N' E' : Type*} [Group N'] [Group E'] (T : GroupExtension N' E' Q) :
    N' × N →* S.pullbackSubgroup T.rightHom :=
  (T.inl.prodMap S.inl).codRestrict _ fun p => by simp [rightHom_inl]

@[simp]
theorem coe_pullbackSubgroupProdInl {N' E' : Type*} [Group N'] [Group E']
    (T : GroupExtension N' E' Q) (p : N' × N) :
    (S.pullbackSubgroupProdInl T p : E' × E) = (T.inl p.1, S.inl p.2) :=
  (rfl)

/-- If an extension induces an action of `Q` on its kernel, then its pullback along `q : G →* Q`
induces the action of `G` through `q`. -/
theorem InducesAction.pullback {S : GroupExtension N E Q} [MulDistribMulAction Q N]
    (hact : S.InducesAction) (q : G →* Q) :
    letI := MulDistribMulAction.compHom N q
    (S.pullback q).InducesAction := by
  let := MulDistribMulAction.compHom N q
  rw [inducesAction_iff]
  intro x n
  -- The element `g` of `G` acts as `q g`, by the definition of `MulDistribMulAction.compHom`.
  have h : (S.pullback q).rightHom x • n = S.conjAct x.val.2 n := by
    rw [pullback_rightHom_apply]
    exact (congrArg (· • n) ((S.mem_pullbackSubgroup q).1 x.property)).trans
      (S.inducesAction_iff.1 hact _ n).symm
  apply (S.pullback q).inl_injective
  rw [inl_conjAct_comm, h]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp
  · simp [inl_conjAct_comm]

/-- If `G` acts on the kernel of `S` through `q : G →* Q`, then the pullback of `S` along `q`
induces the action of `G`. This is `InducesAction.pullback` for an action of `G` that is given
beforehand. -/
theorem InducesAction.pullback_of_smul_eq [MulDistribMulAction Q N] [MulDistribMulAction G N]
    {S : GroupExtension N E Q} (hact : S.InducesAction) (q : G →* Q)
    (hq : ∀ (g : G) (n : N), g • n = q g • n) : (S.pullback q).InducesAction := by
  obtain rfl : ‹MulDistribMulAction G N› = MulDistribMulAction.compHom N q :=
    MulDistribMulAction.ext (funext₂ hq)
  exact hact.pullback q

section Comparison

variable {N' E' : Type*} [Group N'] [Group E'] (T : GroupExtension N' E' G)
  (φ : E' →* E) (e : N' ≃* N) (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom)

/-- A morphism of group extensions inducing an isomorphism on kernels identifies the source
extension with the pullback of the target. The comparison sends `x` to `(T.rightHom x, φ x)`.
The kernel of the pullback is labelled by the source kernel using `e`. -/
noncomputable def equivPullback : T.Equiv ((S.pullback q).relabelKer e) := by
  refine Equiv.ofMonoidHom (S.pullbackLift q T.rightHom φ hπ) ?_ ?_
  · rw [S.pullbackLift_comp_inl q φ hπ hinl]
    exact ((S.pullback q).relabelKer_inl e).symm
  · rw [relabelKer_rightHom, pullback_rightHom_comp_pullbackLift]

/-- The coordinates of the comparison are the source projection and the given morphism. -/
@[simp]
theorem coe_equivPullback_apply (x : E') :
    (S.equivPullback q T φ e hinl hπ x : G × E) = (T.rightHom x, φ x) := (rfl)

end Comparison

/-- **Splittings of the pullback are lifts of `q`.** A splitting `g ↦ (g, ℓ g)` of the pullback is
the same as a homomorphism `ℓ : G →* E` with `S.rightHom ∘ ℓ = q`. -/
def pullbackSplittingEquiv :
    (S.pullback q).Splitting ≃ {ℓ : G →* E // S.rightHom.comp ℓ = q} where
  toFun s := ⟨(S.pullbackSnd q).comp s.toMonoidHom, by
    rw [← MonoidHom.comp_assoc, rightHom_comp_pullbackSnd, MonoidHom.comp_assoc]
    ext g
    exact congrArg q (Splitting.rightHom_splitting s g)⟩
  invFun ℓ := ⟨S.pullbackLift q (MonoidHom.id G) ℓ.val ℓ.property, fun _ => by simp⟩
  left_inv s := by
    refine DFunLike.coe_injective (funext fun g => Subtype.ext (Prod.ext ?_ rfl))
    exact (Splitting.rightHom_splitting s g).symm
  right_inv ℓ := by
    ext g
    rfl

@[simp]
theorem coe_pullbackSplittingEquiv_apply (s : (S.pullback q).Splitting) (g : G) :
    (S.pullbackSplittingEquiv q s : G →* E) g = (s g : G × E).2 :=
  (rfl)

@[simp]
theorem coe_pullbackSplittingEquiv_symm_apply (ℓ : {ℓ : G →* E // S.rightHom.comp ℓ = q}) (g : G) :
    ((S.pullbackSplittingEquiv q).symm ℓ g : G × E) = (g, ℓ.val g) :=
  (rfl)

section Restriction

variable {S} {N' E' : Type*} [Group N'] [Group E'] (T : GroupExtension N' E' G)
  (φ : E' →* E) (e : N' ≃* N) (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom) (s : S.Splitting)

/-- Restrict a splitting across a square of extensions identifying their kernels. In the
pullback coordinates of `GroupExtension.equivPullback` this sends `g` to `(g, s (q g))`. -/
noncomputable def Splitting.restrictOfPullback : T.Splitting :=
  let t := (S.pullbackSplittingEquiv q).symm ⟨s.toMonoidHom.comp q, by ext; simp⟩
  (S.equivPullback q T φ e hinl hπ).splittingEquiv.symm
    ⟨t.toMonoidHom, by rw [relabelKer_rightHom]; exact t.rightInverse_rightHom⟩

/-- The two coordinates determine each value of the restricted splitting. -/
theorem Splitting.restrictOfPullback_apply_eq_iff (g : G) (x : E') :
    s.restrictOfPullback q T φ e hinl hπ g = x ↔ T.rightHom x = g ∧ φ x = s (q g) := by
  let F := S.equivPullback q T φ e hinl hπ
  rw [← F.injective.eq_iff, ← Subtype.val_injective.eq_iff]
  simp [F, restrictOfPullback, Prod.ext_iff, eq_comm]

/-- Restriction recovers the original splitting along the base map. -/
@[simp]
theorem Splitting.map_restrictOfPullback_apply (g : G) :
    φ (s.restrictOfPullback q T φ e hinl hπ g) = s (q g) :=
  ((s.restrictOfPullback_apply_eq_iff q T φ e hinl hπ g _).mp rfl).2

/-- A splitting is the restriction precisely when the square of splittings commutes. -/
theorem Splitting.restrictOfPullback_eq_iff (t : T.Splitting) :
    s.restrictOfPullback q T φ e hinl hπ = t ↔ ∀ g, φ (t g) = s (q g) := by
  simp [DFunLike.ext_iff, restrictOfPullback_apply_eq_iff]

/-- A local splitting represents the restricted conjugacy class exactly when its image and
`s ∘ q` are conjugate by a single element of the target kernel. -/
theorem Splitting.isConj_restrictOfPullback_iff (t : T.Splitting) :
    T.IsConj (s.restrictOfPullback q T φ e hinl hπ) t ↔
      ∃ n : N, ∀ g, s (q g) = S.inl n * φ (t g) * (S.inl n)⁻¹ := by
  have h (n : N') : φ (T.inl n) = S.inl (e n) := DFunLike.congr_fun hinl n
  rw [IsConj, e.surjective.exists]
  simp [funext_iff, restrictOfPullback_apply_eq_iff, rightHom_inl, h, eq_comm]

/-- Restriction preserves kernel conjugacy. -/
theorem IsConj.restrictOfPullback {s u : S.Splitting} (h : S.IsConj s u) :
    T.IsConj (s.restrictOfPullback q T φ e hinl hπ) (u.restrictOfPullback q T φ e hinl hπ) := by
  obtain ⟨n, hn⟩ := h
  rw [Splitting.isConj_restrictOfPullback_iff]
  exact ⟨n, fun g ↦ by rw [Splitting.map_restrictOfPullback_apply]; exact congrFun hn (q g)⟩

/-- Conjugating the comparison of total groups changes the restricted splitting only up to
kernel conjugacy. The two base maps need not coincide. -/
theorem Splitting.isConj_restrictOfPullback_of_conj
    {q' : G →* Q} {φ' : E' →* E} {e' : N' ≃* N}
    (hinl' : φ'.comp T.inl = S.inl.comp e'.toMonoidHom)
    (hπ' : S.rightHom.comp φ' = q'.comp T.rightHom)
    (b : E) (hb : ∀ x, φ' x = b * φ x * b⁻¹) :
    T.IsConj (s.restrictOfPullback q' T φ' e' hinl' hπ')
      (s.restrictOfPullback q T φ e hinl hπ) := by
  rw [isConj_restrictOfPullback_iff]
  -- The discrepancy between the two lifts of `S.rightHom b` is `s (S.rightHom b) * b⁻¹`.
  refine ⟨(s.semidirectProductMulEquiv.symm b).left⁻¹, fun g ↦ ?_⟩
  have hq : q' g = S.rightHom b * q g * (S.rightHom b)⁻¹ := by
    obtain ⟨x, rfl⟩ := T.rightHom_surjective g
    have hp : S.rightHom (φ x) = q (T.rightHom x) := DFunLike.congr_fun hπ x
    simpa [hb, hp] using (DFunLike.congr_fun hπ' x).symm
  simp [hq, hb, mul_assoc]

end Restriction

section Comap

variable {G' : Type*} [Group G'] (f : G' →* G)

/-- A section of the pullback of `S` along `q`, read at `f g'`, as a section of the pullback of
`S` along `q.comp f`. -/
def pullbackSectionComap (σ : (S.pullback q).Section) : (S.pullback (q.comp f)).Section where
  toFun g := ⟨(g, S.pullbackSnd q (σ (f g))), by
    rw [mem_pullbackSubgroup, MonoidHom.comp_apply, ← MonoidHom.comp_apply S.rightHom,
      rightHom_comp_pullbackSnd, MonoidHom.comp_apply, σ.rightHom_section]⟩
  rightInverse_rightHom _ := S.pullback_rightHom_apply _ _

@[simp]
theorem coe_pullbackSectionComap_apply (σ : (S.pullback q).Section) (g : G') :
    (S.pullbackSectionComap q f σ g : G' × E) = (g, S.pullbackSnd q (σ (f g))) :=
  (rfl)

/-- `GroupExtension.pullbackSectionComap` sends a normalized section to a normalized section. -/
theorem pullbackSectionComap_apply_one {σ : (S.pullback q).Section} (hσ : σ 1 = 1) :
    S.pullbackSectionComap q f σ 1 = 1 :=
  Subtype.ext (Prod.ext (by simp) (by simp [hσ]))

end Comap

/-- **The pullback splits exactly when `q` lifts through `S`.** -/
theorem nonempty_splitting_pullback_iff :
    Nonempty (S.pullback q).Splitting ↔ ∃ ℓ : G →* E, S.rightHom.comp ℓ = q :=
  ⟨fun ⟨s⟩ => ⟨_, (S.pullbackSplittingEquiv q s).property⟩,
    fun ⟨ℓ, hℓ⟩ => ⟨(S.pullbackSplittingEquiv q).symm ⟨ℓ, hℓ⟩⟩⟩

/-- **The pullback of a central extension is central.** -/
theorem range_pullback_inl_le_center (hS : S.inl.range ≤ Subgroup.center E) :
    (S.pullback q).inl.range ≤ Subgroup.center (S.pullbackSubgroup q) := by
  rintro _ ⟨n, rfl⟩
  refine Subgroup.mem_center_iff.2 fun x => Subtype.ext (Prod.ext ?_ ?_)
  · simp
  · exact Subgroup.mem_center_iff.1 (hS ⟨n, rfl⟩) (x : G × E).2

section SectionComap

variable {M E Q G G' : Type*} [Group M] [Group E] [Group Q] [Group G] [Group G']
  (S : GroupExtension M E Q) (q : G →* Q) (f : G' →* G)

variable [MulDistribMulAction G M] [MulDistribMulAction G' M]

/-- If the pullbacks of an extension along `q` and along `q.comp f` induce the actions of `G` and of
`G'` on the kernel, then `G'` acts through `f`. -/
theorem smul_eq_smul_of_inducesAction_pullback (hact : (S.pullback q).InducesAction)
    (hact' : (S.pullback (q.comp f)).InducesAction) (g : G') (m : M) : g • m = f g • m := by
  let σ := (S.pullback q).surjInvRightHom
  have h₁ := congrArg (S.pullbackSnd (q.comp f))
    ((S.pullbackSectionComap q f σ).inl_smul hact' g m)
  have h₂ := congrArg (S.pullbackSnd q) (σ.inl_smul hact (f g) m)
  simp only [map_mul, map_inv, ← MonoidHom.comp_apply, pullbackSnd_comp_inl] at h₁ h₂
  apply S.inl_injective
  rw [h₁, h₂]
  simp only [pullbackSnd_apply, coe_pullbackSectionComap_apply]

end SectionComap

end GroupExtension
