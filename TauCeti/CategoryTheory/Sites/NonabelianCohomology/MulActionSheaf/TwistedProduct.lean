/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Orbit
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Prod

/-!
# Twisted products of sheaves

For a group sheaf morphism `i : K ⟶ G`, form the balanced quotient of `G × X` by
`K`. If the action on `X` extends to `G`, translation identifies this quotient with
`Q × X` for any locally surjective presentation of `Q` with fibres the cosets `g i(K)`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace CategoryTheory.Sheaf.MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}} (i : K ⟶ G) [HasWeakSheafify J (Type w)]

section Balanced

variable (X : MulActionSheaf K)

/-- The twisted product of G with a K-sheaf, modulo K acting
by `h • (g,x) = (g (i h)⁻¹, h • x)`. -/
abbrev twistedProduct : Sheaf J (Type w) :=
  ((mulRight i).prod X).orbitSheaf (𝟙 _)

/-- Projection of pairs to the twisted product. -/
abbrev twistedProductProjection :
    ((mulRight i).prod X).sheaf ⟶ twistedProduct i X :=
  ((mulRight i).prod X).toOrbitSheaf (𝟙 _)

section Descent

variable {F : Sheaf J (Type w)}
  (φ : ((mulRight i).prod X).sheaf ⟶ F)
  (hφ : ∀ (A : Cᵒᵖ) (g : G.obj.obj A)
    (h : K.obj.obj A) (x : X.sheaf.obj.obj A),
    φ.hom.app A (g * i.hom.app A h, x) =
      φ.hom.app A (g, h • x))

/-- Descend a balanced morphism from `G × X` to the twisted product. -/
def twistedProductDesc : twistedProduct i X ⟶ F :=
  orbitSheafDesc (i := 𝟙 _) φ fun A h p ↦ by
    let g : G.obj.obj A := p.1
    have e := hφ A (g * (i.hom.app A h)⁻¹) h p.2
    rw [inv_mul_cancel_right] at e
    exact e.symm

/-- The descended map factors the balanced map through the projection. -/
@[reassoc (attr := simp)]
theorem twistedProductProjection_desc :
    twistedProductProjection i X ≫ twistedProductDesc i X φ hφ = φ := by
  unfold twistedProductProjection twistedProductDesc
  exact toOrbitSheaf_orbitSheafDesc _ _

/-- On the class of a pair, descent evaluates the original balanced morphism. -/
@[simp]
theorem twistedProductDesc_app_projection (A : Cᵒᵖ)
    (g : G.obj.obj A) (x : X.sheaf.obj.obj A) :
    (twistedProductDesc i X φ hφ).hom.app A
      ((twistedProductProjection i X).hom.app A (g, x)) = φ.hom.app A (g, x) := by
  let p : ((mulRight i).prod X).sheaf.obj.obj A := (g, x)
  exact congrArg (fun ψ ↦ ψ.hom.app A p) (twistedProductProjection_desc i X φ hφ)

end Descent

/-- For a sectionwise injection, the first coordinate makes the balancing action free,
so equality of classes is witnessed by a single section of K. -/
theorem twistedProductProjection_app_eq_iff [J.WEqualsLocallyBijective (Type w)]
    (hi : ∀ A, Function.Injective (i.hom.app A)) (A : Cᵒᵖ)
    (g g' : G.obj.obj A) (x x' : X.sheaf.obj.obj A) :
    (twistedProductProjection i X).hom.app A (g, x) =
        (twistedProductProjection i X).hom.app A (g', x') ↔
      ∃ h : K.obj.obj A,
        g * i.hom.app A h = g' ∧ h • x' = x := by
  let P := (mulRight i).prod X
  have : ∀ B, IsCancelSMul (K.obj.obj B) (P.sheaf.obj.obj B) := fun B ↦
    { right_cancel' := fun a b z e ↦ by
        let t : G.obj.obj B := z.1
        have ht : t * (i.hom.app B a)⁻¹ = t * (i.hom.app B b)⁻¹ :=
          congrArg (fun v ↦ v.1) e
        exact hi B (inv_injective (mul_left_cancel ht)) }
  let p : P.sheaf.obj.obj A := (g, x)
  let q : P.sheaf.obj.obj A := (g', x')
  rw [toOrbitSheaf_hom_app (𝟙 K) p, toOrbitSheaf_hom_app (𝟙 K) q,
    orbitSheafMk_id_eq_iff]
  refine exists_congr fun h ↦ ?_
  change (g' * (i.hom.app A h)⁻¹, h • x') = (g, x) ↔ _
  rw [Prod.mk.injEq, mul_inv_eq_iff_eq_mul, eq_comm (a := g')]

end Balanced

variable (X : MulActionSheaf G)

variable {Q : Sheaf J (Type w)} (π : G.obj ⋙ forget GrpCat ⟶ Q.obj)
  (hπ : ∀ (A : Cᵒᵖ) (g g' : G.obj.obj A), π.app A g = π.app A g' ↔
    g⁻¹ * g' ∈ (i.hom.app A).hom.range)

-- The first coordinate of the product is typed as a section of the underlying set sheaf.
-- Give it the group type explicitly so Lean selects the action on X.
private def positions :
    ((mulRight i).prod (compHom i X)).sheaf ⟶
    Q ⊗ X.sheaf where
  hom :=
    { app A := ↾fun p ↦ (π.app A p.1,
        (show G.obj.obj A from p.1) • p.2)
      naturality A B f := by
        ext p
        have hn := ConcreteCategory.congr_hom (π.naturality f) p.1
        exact Prod.ext hn
          (X.map_smul f p.1 p.2).symm }

omit [HasWeakSheafify J (Type w)] in
include hπ in
private theorem positions_eq_iff (A : Cᵒᵖ)
    (p q : ((mulRight i).prod (compHom i X)).sheaf.obj.obj A) :
    (positions i X π).hom.app A p = (positions i X π).hom.app A q ↔
      ∃ h : K.obj.obj A,
        h • q = p := by
  let g : G.obj.obj A := p.1
  let g' : G.obj.obj A := q.1
  change (π.app A p.1, g • p.2) =
    (π.app A q.1, g' • q.2) ↔
      ∃ h : K.obj.obj A,
        (g' * (i.hom.app A h)⁻¹,
          i.hom.app A h • q.2) = (g, p.2)
  rw [Prod.mk.injEq, hπ A g g']
  constructor
  · rintro ⟨⟨h, hh⟩, he⟩
    exact ⟨h, Prod.ext (by dsimp only; rw [hh, mul_inv_rev, inv_inv, mul_inv_cancel_left])
      (by dsimp only; rw [hh, mul_smul, ← he, inv_smul_smul])⟩
  · rintro ⟨h, e⟩
    rw [Prod.mk.injEq, mul_inv_eq_iff_eq_mul] at e
    exact ⟨⟨h, by rw [e.1, inv_mul_cancel_left]⟩, by rw [e.1, mul_smul, e.2]⟩

private def toProduct :
    twistedProduct i (compHom i X) ⟶ Q ⊗ X.sheaf :=
  orbitSheafDesc
    (X := (mulRight i).prod (compHom i X))
    (i := 𝟙 _) (positions i X π)
    fun A h p ↦ (positions_eq_iff i X π hπ A _ p).2 ⟨h, rfl⟩

private theorem toProduct_app (A : Cᵒᵖ)
    (p : ((mulRight i).prod (compHom i X)).sheaf.obj.obj A) :
    (toProduct i X π hπ).hom.app A
      ((twistedProductProjection i (compHom i X)).hom.app A p) =
      (positions i X π).hom.app A p := by
  simp only [toProduct, twistedProductProjection, toOrbitSheaf_hom_app,
    orbitSheafDesc_hom_app_orbitSheafMk]

variable [hlocal : Presheaf.IsLocallySurjective J π]

-- As in MulActionSheaf.isIso_latticeDesc, compare local representatives on a common cover.
private theorem isIso_toProduct : IsIso (toProduct i X π hπ) := by
  let proj := twistedProductProjection i (compHom i X)
  have : Presheaf.IsLocallySurjective J proj.hom :=
    isLocallySurjective_toOrbitSheaf _ _
  refine (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨⟨fun {A} x y h ↦ ?_⟩, ⟨?_⟩⟩
  · refine J.superset_covering (fun B f hf ↦ ?_) (J.intersection_covering
      (Presheaf.imageSieve_mem J proj.hom x) (Presheaf.imageSieve_mem J proj.hom y))
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hf
    have e := congrArg ((Q ⊗ X.sheaf).obj.map f.op) h
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hp, ← hq,
      toProduct_app i X π hπ _ p, toProduct_app i X π hπ _ q] at e
    obtain ⟨a, ha⟩ := (positions_eq_iff i X π hπ _ p q).1 e
    apply hp.symm.trans
    apply Eq.trans _ hq
    rw [← ha]
    simp only [proj, twistedProductProjection, toOrbitSheaf_hom_app, orbitSheafMk_id_smul]
  · rintro A ⟨x, y⟩
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J π x)
    rintro B f ⟨g₀, hg⟩
    let g : G.obj.obj (op B) := g₀
    let z := X.sheaf.obj.map f.op y
    exact ⟨proj.hom.app _ (g, g⁻¹ • z), (toProduct_app i X π hπ _ _).trans
      (Prod.ext hg (smul_inv_smul g z))⟩

/-- Translation identifies the twisted product with the ordinary product for any sheaf
whose action extends to G. -/
def twistedProductIso :
    twistedProduct i (compHom i X) ≅ Q ⊗ X.sheaf :=
  have := isIso_toProduct i X π hπ
  asIso (toProduct i X π hπ)

/-- The comparison sends the class of `(g,x)` to `([g],g • x)`. -/
@[simp]
theorem twistedProductIso_hom_app_projection (A : Cᵒᵖ)
    (g : G.obj.obj A) (x : X.sheaf.obj.obj A) :
    dsimp% (twistedProductIso i X π hπ).hom.hom.app A
        ((twistedProductProjection i (compHom i X)).hom.app A (g, x)) =
      (π.app A g, g • x) :=
  toProduct_app i X π hπ A (g, x)

/-- For a lift of the first position, translate the second section back by its inverse. -/
@[simp]
theorem twistedProductIso_inv_app_projection (A : Cᵒᵖ)
    (g : G.obj.obj A) (y : X.sheaf.obj.obj A) :
    dsimp% (twistedProductIso i X π hπ).inv.hom.app A
        (π.app A g, y) =
      (twistedProductProjection i (compHom i X)).hom.app A
        (g, g⁻¹ • y) := by
  let e := (sheafToPresheaf _ _).mapIso (twistedProductIso i X π hπ)
  refine (congrArg (e.inv.app A) ?_).trans (e.hom_inv_id_app_apply A _)
  exact (twistedProductIso_hom_app_projection i X π hπ A g (g⁻¹ • y) |>.trans
    (congrArg (_, ·) (smul_inv_smul g y))).symm

end CategoryTheory.Sheaf.MulActionSheaf
