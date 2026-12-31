/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Splittings, their ranges, and semidirect-product decompositions

The range of a splitting complements the included kernel of an extension, and the range
determines the splitting uniquely. Conversely, a subgroup on which the projection to the quotient
restricts to a bijection is the range of a splitting, `GroupExtension.Splitting.ofBijective`.
Equivalences of extensions and compatible multiplicative equivalences on the middle and quotient
groups transport splittings in both directions, and a homomorphism of extensions of the same
quotient carries splittings to splittings, preserving kernel conjugacy
(`GroupExtension.IsConj.map`). A homomorphism of the middle groups that covers an isomorphism of the
quotients does the same (`GroupExtension.Splitting.mapOfMulEquiv`,
`GroupExtension.IsConj.mapOfMulEquiv`). These results allow splitting criteria to be
interpreted as existence criteria for actual subgroup complements. An endomorphism of the middle
group that is compatible with the inclusion of the kernel and with a splitting is compatible with
the projection, `GroupExtension.Splitting.rightHom_comp_eq_comp_rightHom`. This file also supplies
the evaluation and inverse formulas for Mathlib's
`GroupExtension.Splitting.semidirectProductMulEquiv`,
expressing the semidirect-product components of an extension element `e` in terms of
`S.rightHom e` and `e * (s (S.rightHom e))⁻¹`.
`GroupExtension.Splitting.center_inf_range_inl` describes the part of the centre in the kernel.
-/

public section

/- `SemidirectProduct.right_splitting` computes the second coordinate of any splitting of a
semidirect product extension, so it is a simp lemma. -/
attribute [simp] SemidirectProduct.right_splitting

namespace GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G]
  {S : GroupExtension N E G}

@[to_additive (attr := simp)]
theorem Splitting.toMonoidHom_apply (s : S.Splitting) (g : G) :
    s.toMonoidHom g = s g := (rfl)

@[simp]
theorem Splitting.conjAct_apply (s : S.Splitting) (g : G) :
    s.conjAct g = S.conjAct (s g) := (rfl)

/-- Including the kernel intertwines `s.conjAct` with conjugation by `s g` in `E`. -/
theorem Splitting.inl_conjAct (s : S.Splitting) (g : G) (n : N) :
    S.inl (s.conjAct g n) = s g * S.inl n * (s g)⁻¹ := by
  rw [s.conjAct_apply, S.inl_conjAct_comm]

@[simp]
theorem Splitting.semidirectProductToGroupExtensionEquiv_apply (s : S.Splitting)
    (x : N ⋊[s.conjAct] G) :
    s.semidirectProductToGroupExtensionEquiv x = S.inl x.left * s x.right := by
  obtain ⟨n, g⟩ := x
  rfl

@[simp]
theorem Splitting.semidirectProductMulEquiv_apply (s : S.Splitting) (x : N ⋊[s.conjAct] G) :
    s.semidirectProductMulEquiv x = S.inl x.left * s x.right :=
  s.semidirectProductToGroupExtensionEquiv_apply x

theorem Splitting.semidirectProductMulEquiv_inl (s : S.Splitting) (n : N) :
    s.semidirectProductMulEquiv (SemidirectProduct.inl n) = S.inl n := by
  simp

theorem Splitting.semidirectProductMulEquiv_inr (s : S.Splitting) (g : G) :
    s.semidirectProductMulEquiv (SemidirectProduct.inr g) = s g := by
  simp

@[simp]
theorem Splitting.semidirectProductMulEquiv_comp_inl (s : S.Splitting) :
    (MonoidHom.ofClass s.semidirectProductMulEquiv).comp SemidirectProduct.inl = S.inl :=
  MonoidHom.ext s.semidirectProductMulEquiv_inl

@[simp]
theorem Splitting.semidirectProductMulEquiv_comp_inr (s : S.Splitting) :
    (MonoidHom.ofClass s.semidirectProductMulEquiv).comp SemidirectProduct.inr = s.toMonoidHom :=
  MonoidHom.ext s.semidirectProductMulEquiv_inr

/-- The right semidirect-product component under `s.semidirectProductMulEquiv.symm` is
`S.rightHom`. -/
@[simp]
theorem Splitting.semidirectProductMulEquiv_symm_right (s : S.Splitting) (e : E) :
    (s.semidirectProductMulEquiv.symm e).right = S.rightHom e := by
  simpa using (congrArg S.rightHom
    (s.semidirectProductMulEquiv_apply (s.semidirectProductMulEquiv.symm e))).symm

@[simp]
theorem Splitting.rightHom_comp_semidirectProductMulEquiv_symm (s : S.Splitting) :
    SemidirectProduct.rightHom.comp (MonoidHom.ofClass s.semidirectProductMulEquiv.symm) =
      S.rightHom :=
  MonoidHom.ext s.semidirectProductMulEquiv_symm_right

/-- Including the left semidirect-product component of `s.semidirectProductMulEquiv.symm e` into
`E` gives `e * (s (S.rightHom e))⁻¹`. -/
@[simp]
theorem Splitting.inl_semidirectProductMulEquiv_symm_left (s : S.Splitting) (e : E) :
    S.inl (s.semidirectProductMulEquiv.symm e).left = e * (s (S.rightHom e))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← s.semidirectProductMulEquiv_symm_right,
    ← s.semidirectProductMulEquiv_apply, MulEquiv.apply_symm_apply]

@[simp]
theorem Splitting.semidirectProductMulEquiv_symm_inl (s : S.Splitting) (n : N) :
    s.semidirectProductMulEquiv.symm (S.inl n) = SemidirectProduct.inl n :=
  (MulEquiv.symm_apply_eq _).mpr (s.semidirectProductMulEquiv_inl n).symm

@[simp]
theorem Splitting.semidirectProductMulEquiv_symm_splitting (s : S.Splitting) (g : G) :
    s.semidirectProductMulEquiv.symm (s g) = SemidirectProduct.inr g :=
  (MulEquiv.symm_apply_eq _).mpr (s.semidirectProductMulEquiv_inr g).symm

@[simp]
theorem Splitting.semidirectProductMulEquiv_symm_comp_inl (s : S.Splitting) :
    (MonoidHom.ofClass s.semidirectProductMulEquiv.symm).comp S.inl = SemidirectProduct.inl :=
  MonoidHom.ext s.semidirectProductMulEquiv_symm_inl

@[simp]
theorem Splitting.semidirectProductMulEquiv_symm_comp_toMonoidHom (s : S.Splitting) :
    (MonoidHom.ofClass s.semidirectProductMulEquiv.symm).comp s.toMonoidHom =
      SemidirectProduct.inr :=
  MonoidHom.ext s.semidirectProductMulEquiv_symm_splitting

/-- The image of a section is a right transversal of the included kernel. -/
theorem Section.isComplement_range (σ : S.Section) :
    Subgroup.IsComplement (S.inl.range : Set E) (Set.range σ) := by
  rw [S.range_inl_eq_ker_rightHom, Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  intro e
  refine ⟨⟨σ (S.rightHom e), Set.mem_range_self _⟩, by simp, ?_⟩
  rintro ⟨_, g, rfl⟩ hg
  have he : S.rightHom e = g := by simpa [mul_inv_eq_one] using hg
  exact Subtype.ext (congrArg σ he.symm)

/-- The range of a splitting is a complement of the included kernel. -/
theorem Splitting.isComplement'_range (s : S.Splitting) :
    S.inl.range.IsComplement' s.toMonoidHom.range :=
  -- The underlying set of the homomorphism range is the range of the section.
  s.toSection.isComplement_range

/-- Two splittings with the same range are equal. -/
theorem Splitting.eq_of_range_eq (s t : S.Splitting)
    (h : s.toMonoidHom.range = t.toMonoidHom.range) : s = t := by
  apply DFunLike.ext
  intro g
  have hg : s g ∈ t.toMonoidHom.range := h ▸ (⟨g, rfl⟩ : s g ∈ s.toMonoidHom.range)
  obtain ⟨g', hg'⟩ := hg
  have : g' = g := by
    simpa using congrArg S.rightHom hg'
  simpa [this] using hg'.symm

/-- An endomorphism of an extension that is compatible with the inclusion of the kernel and with
a splitting is compatible with the projection to the quotient. -/
theorem Splitting.rightHom_comp_eq_comp_rightHom (s : S.Splitting) {FN : N →* N} {FE : E →* E}
    {FG : G →* G} (hinl : S.inl.comp FN = FE.comp S.inl)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) :
    S.rightHom.comp FE = FG.comp S.rightHom := by
  ext e
  obtain ⟨n, hn⟩ := S.exists_eq_inl_mul_of_rightHom_eq (e := e) (e' := s (S.rightHom e))
    (s.rightHom_splitting _).symm
  have he : FE e = S.inl (FN n) * s (FG (S.rightHom e)) := by
    have h₁ : FE (S.inl n) = S.inl (FN n) := (DFunLike.congr_fun hinl n).symm
    have h₂ : FE (s (S.rightHom e)) = s (FG (S.rightHom e)) :=
      (DFunLike.congr_fun hs (S.rightHom e)).symm
    rw [← h₁, ← h₂, ← map_mul, ← hn]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he, map_mul, S.rightHom_inl, one_mul,
    s.rightHom_splitting]

/-- The splitting of `S` with range a subgroup `K` of `E` on which `S.rightHom` restricts to a
bijection onto `G`: it sends `g` to the unique element of `K` over `g`. -/
noncomputable def Splitting.ofBijective (K : Subgroup E)
    (hK : Function.Bijective (S.rightHom.comp K.subtype)) : S.Splitting where
  toMonoidHom := K.subtype.comp (MulEquiv.ofBijective _ hK).symm.toMonoidHom
  rightInverse_rightHom g := (MulEquiv.ofBijective _ hK).apply_symm_apply g

@[simp]
theorem Splitting.ofBijective_mem (K : Subgroup E)
    (hK : Function.Bijective (S.rightHom.comp K.subtype)) (g : G) :
    Splitting.ofBijective K hK g ∈ K :=
  Subtype.property _

/-- An element of `K` is the value of `Splitting.ofBijective K hK` at its image in `G`. -/
@[simp]
theorem Splitting.ofBijective_rightHom {K : Subgroup E}
    (hK : Function.Bijective (S.rightHom.comp K.subtype)) {e : E} (he : e ∈ K) :
    Splitting.ofBijective K hK (S.rightHom e) = e :=
  congrArg Subtype.val (hK.1 (a₁ := ⟨_, Splitting.ofBijective_mem K hK _⟩) (a₂ := ⟨e, he⟩)
    (by simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using
      (Splitting.ofBijective K hK).rightHom_splitting _))

@[simp]
theorem Splitting.range_ofBijective (K : Subgroup E)
    (hK : Function.Bijective (S.rightHom.comp K.subtype)) :
    (Splitting.ofBijective K hK).toMonoidHom.range = K := by
  refine le_antisymm ?_ fun e he ↦ ⟨S.rightHom e, Splitting.ofBijective_rightHom hK he⟩
  rintro _ ⟨g, rfl⟩
  exact Splitting.ofBijective_mem K hK g

variable {E' : Type*} [Group E'] {S' : GroupExtension N E' G}

/-- An equivalence of extensions induces a bijection on their splittings. -/
def Equiv.splittingEquiv (e : S.Equiv S') : S.Splitting ≃ S'.Splitting where
  toFun s :=
    { toMonoidHom := e.toMulEquiv.toMonoidHom.comp s.toMonoidHom
      rightInverse_rightHom g := by simp }
  invFun s :=
    { toMonoidHom := e.symm.toMulEquiv.toMonoidHom.comp s.toMonoidHom
      rightInverse_rightHom g := by simp }
  left_inv s := by
    apply DFunLike.ext
    intro g
    exact e.symm_apply_apply (s g)
  right_inv s := by
    apply DFunLike.ext
    intro g
    exact e.apply_symm_apply (s g)

@[simp]
theorem Equiv.splittingEquiv_apply (e : S.Equiv S') (s : S.Splitting) (g : G) :
    e.splittingEquiv s g = e (s g) := (rfl)

@[simp]
theorem Equiv.splittingEquiv_symm_apply (e : S.Equiv S') (s : S'.Splitting) (g : G) :
    e.splittingEquiv.symm s g = e.symm (s g) := (rfl)

/-- Equivalent extensions split simultaneously. -/
theorem Equiv.nonempty_splitting_iff (e : S.Equiv S') :
    Nonempty S.Splitting ↔ Nonempty S'.Splitting :=
  e.splittingEquiv.nonempty_congr

section MapOfMulEquiv

variable {N' G' : Type*} [Group N'] [Group G'] {T : GroupExtension N' E' G'} (φ : E →* E')
  (q : G ≃* G') (h : ∀ e, T.rightHom (φ e) = q (S.rightHom e))

/-- A homomorphism `φ` of the middle groups of two extensions, covering an isomorphism `q` of the
quotients, carries a splitting `s` to the splitting `φ ∘ s ∘ q⁻¹`. -/
@[to_additive
  /-- A homomorphism `φ` of the middle groups of two additive extensions, covering an isomorphism
  `q` of the quotients, carries a splitting `s` to the splitting `φ ∘ s ∘ q⁻¹`. -/]
def Splitting.mapOfMulEquiv (s : S.Splitting) : T.Splitting where
  toMonoidHom := (φ.comp s.toMonoidHom).comp q.symm.toMonoidHom
  rightInverse_rightHom g := by simp [h]

@[to_additive (attr := simp)]
theorem Splitting.mapOfMulEquiv_apply (s : S.Splitting) (g : G') :
    s.mapOfMulEquiv φ q h g = φ (s (q.symm g)) :=
  (rfl)

/-- Transporting a splitting along `φ` over `q` and then along `ψ` over `r` is transporting it along
`ψ ∘ φ` over `r ∘ q`. -/
@[to_additive
  /-- Transporting a splitting of additive extensions along `φ` over `q` and then along `ψ` over `r`
  is transporting it along `ψ ∘ φ` over `r ∘ q`. -/]
theorem Splitting.mapOfMulEquiv_mapOfMulEquiv {N'' E'' G'' : Type*} [Group N''] [Group E'']
    [Group G''] {U : GroupExtension N'' E'' G''} (ψ : E' →* E'') (r : G' ≃* G'')
    (hψ : ∀ e, U.rightHom (ψ e) = r (T.rightHom e)) (s : S.Splitting) :
    (s.mapOfMulEquiv φ q h).mapOfMulEquiv ψ r hψ =
      s.mapOfMulEquiv (ψ.comp φ) (q.trans r) (fun e ↦ by simp [hψ, h]) :=
  (rfl)

/-- A homomorphism of extensions covering an isomorphism of the quotients preserves kernel
conjugacy of splittings. -/
theorem IsConj.mapOfMulEquiv {t u : S.Splitting} (htu : S.IsConj t u) :
    T.IsConj (t.mapOfMulEquiv φ q h) (u.mapOfMulEquiv φ q h) := by
  obtain ⟨n, hn⟩ := htu
  obtain ⟨n', hn'⟩ : φ (S.inl n) ∈ T.inl.range := by
    rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, h, S.rightHom_inl, map_one]
  exact ⟨n', funext fun g ↦ by simp [hn, hn']⟩

end MapOfMulEquiv

section Map

variable {N' : Type*} [Group N'] {T : GroupExtension N' E' G} (φ : E →* E')
  (hφ : ∀ e, T.rightHom (φ e) = S.rightHom e)

/-- A homomorphism `φ` of the middle groups of two extensions of `G`, compatible with the
projections, carries a splitting `s` to the splitting `φ ∘ s`. -/
def Splitting.map (s : S.Splitting) : T.Splitting where
  toMonoidHom := φ.comp s.toMonoidHom
  rightInverse_rightHom g := by simp [hφ]

@[simp]
theorem Splitting.coe_map (s : S.Splitting) : ⇑(s.map φ hφ) = φ ∘ s :=
  (rfl)

@[simp]
theorem Splitting.map_id (s : S.Splitting) : s.map (MonoidHom.id E) (fun _ ↦ rfl) = s :=
  (rfl)

theorem Splitting.map_map {N'' E'' : Type*} [Group N''] [Group E''] {U : GroupExtension N'' E'' G}
    (ψ : E' →* E'') (hψ : ∀ e, U.rightHom (ψ e) = T.rightHom e) (s : S.Splitting) :
    (s.map φ hφ).map ψ hψ = s.map (ψ.comp φ) (fun e ↦ by simp [hψ, hφ]) :=
  (rfl)

/-- Over the identity of the quotient, `GroupExtension.Splitting.mapOfMulEquiv` is
`GroupExtension.Splitting.map`. -/
@[simp]
theorem Splitting.mapOfMulEquiv_refl (h : ∀ e, T.rightHom (φ e) = MulEquiv.refl G (S.rightHom e))
    (s : S.Splitting) : s.mapOfMulEquiv φ (.refl G) h = s.map φ (by simpa using h) :=
  (rfl)

/-- A homomorphism of extensions of `G` compatible with the projections preserves kernel conjugacy
of splittings. -/
theorem IsConj.map {t u : S.Splitting} (h : S.IsConj t u) :
    T.IsConj (t.map φ hφ) (u.map φ hφ) := by
  simpa only [Splitting.mapOfMulEquiv_refl] using
    h.mapOfMulEquiv φ (.refl G) fun e ↦ by simpa using hφ e

end Map

section MulEquiv

variable (S)

/-- Compatible multiplicative equivalences `(eE, eG)` on the middle and quotient groups of two
group extensions induce a bijection between their splittings, sending `s` to `eE ∘ s ∘ eG.symm`. -/
@[to_additive
  /-- Compatible additive equivalences `(eE, eG)` on the middle and quotient groups of two additive
  group extensions induce a bijection between their splittings, sending `s` to
  `eE ∘ s ∘ eG.symm`. -/]
def splittingEquivOfMulEquiv {N' E' G' : Type*} [Group N'] [Group E'] [Group G']
    (S' : GroupExtension N' E' G') (eE : E ≃* E') (eG : G ≃* G')
    (hright : S'.rightHom.comp eE.toMonoidHom = eG.toMonoidHom.comp S.rightHom) :
    S.Splitting ≃ S'.Splitting where
  toFun s := s.mapOfMulEquiv eE.toMonoidHom eG (DFunLike.congr_fun hright)
  invFun s' := s'.mapOfMulEquiv eE.symm.toMonoidHom eG.symm fun e' ↦ by
    obtain ⟨e, rfl⟩ := eE.surjective e'
    have h : S'.rightHom (eE e) = eG (S.rightHom e) := DFunLike.congr_fun hright e
    simp [h]
  left_inv s := DFunLike.ext _ _ fun _ => by simp
  right_inv s' := DFunLike.ext _ _ fun _ => by simp

@[to_additive (attr := simp)]
theorem splittingEquivOfMulEquiv_apply {N' E' G' : Type*} [Group N'] [Group E'] [Group G']
    (S' : GroupExtension N' E' G') (eE : E ≃* E') (eG : G ≃* G')
    (hright : S'.rightHom.comp eE.toMonoidHom = eG.toMonoidHom.comp S.rightHom)
    (s : S.Splitting) (g' : G') :
    S.splittingEquivOfMulEquiv S' eE eG hright s g' = eE (s (eG.symm g')) :=
  (rfl)

@[to_additive (attr := simp)]
theorem splittingEquivOfMulEquiv_symm_apply {N' E' G' : Type*} [Group N'] [Group E'] [Group G']
    (S' : GroupExtension N' E' G') (eE : E ≃* E') (eG : G ≃* G')
    (hright : S'.rightHom.comp eE.toMonoidHom = eG.toMonoidHom.comp S.rightHom)
    (s' : S'.Splitting) (g : G) :
    (S.splittingEquivOfMulEquiv S' eE eG hright).symm s' g = eE.symm (s' (eG g)) :=
  (rfl)

end MulEquiv

/-- The central elements in the kernel of a split extension are the central elements of the
kernel group that commute with the chosen splitting. -/
theorem Splitting.center_inf_range_inl (s : S.Splitting) :
    Subgroup.center E ⊓ S.inl.range =
      (Subgroup.center N).map S.inl ⊓ Subgroup.centralizer (Set.range s) := by
  ext z
  constructor
  · rintro ⟨hz, c, rfl⟩
    refine ⟨⟨c, Subgroup.mem_center_iff.mpr fun d ↦ S.inl_injective ?_, rfl⟩,
      Subgroup.mem_centralizer_iff.mpr fun w _ ↦ Subgroup.mem_center_iff.mp hz w⟩
    rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hz (S.inl d)]
  · rintro ⟨⟨c, hc, rfl⟩, hs⟩
    refine ⟨Subgroup.mem_center_iff.mpr fun x ↦ ?_, c, rfl⟩
    obtain ⟨y, rfl⟩ := s.semidirectProductMulEquiv.surjective x
    have hd := congrArg S.inl (Subgroup.mem_center_iff.mp hc y.left)
    rw [map_mul, map_mul] at hd
    have hw := Subgroup.mem_centralizer_iff.mp hs _ ⟨y.right, rfl⟩
    rw [s.semidirectProductMulEquiv_apply, mul_assoc, hw, ← mul_assoc, hd, mul_assoc]

/-- If the quotient of a split extension has trivial centre, the centre of the middle group
is the image of the centre of the kernel fixed by conjugation by the splitting. -/
theorem Splitting.center_eq (s : S.Splitting) (hG : Subgroup.center G = ⊥) :
    Subgroup.center E = (Subgroup.center N).map S.inl ⊓ Subgroup.centralizer (Set.range s) := by
  rw [← s.center_inf_range_inl, S.range_inl_eq_ker_rightHom,
    inf_eq_left.mpr (S.rightHom.center_le_ker S.rightHom_surjective hG)]

end GroupExtension
