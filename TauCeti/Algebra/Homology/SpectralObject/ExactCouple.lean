/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.Algebra.Homology.SpectralObject.Tower.FirstPage
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Hom

/-!
# The exact couple of a spectral object indexed by `EInt`

Let `X` be a spectral object in an abelian category `C`, indexed by `EInt`, the integers with
`⊥ = -∞` and `⊤ = +∞` adjoined. Its exact couple (`SpectralObject.exactCouple`), bigraded by
`ℤ × ℤ`, has

* `D(p, q) = H^{p+q}(⊥ ≤ q + 1)` and `E(p, q) = H^{p+q}(q ≤ q + 1)`;
* `i : D(p, q) ⟶ D(p - 1, q + 1)` induced by `q + 1 ≤ q + 2`, of degree `(-1, 1)`;
* `j : D(p, q) ⟶ E(p, q)` induced by the morphism of arrows `(⊥ ≤ q + 1) ⟶ (q ≤ q + 1)`, of
  degree `(0, 0)`;
* `k : E(p, q) ⟶ D(p + 2, q - 1)` the connecting morphism
  `δ : H^{p+q}(q ≤ q + 1) ⟶ H^{p+q+1}(⊥ ≤ q)`, of degree `(2, -1)`.

The triangle is exact at each vertex because the three exactness conditions are the long exact
sequence of the spectral object for `⊥ ≤ q ≤ q + 1` (at `E` and at the target of `k`) and for
`⊥ ≤ q + 1 ≤ q + 2` (at the target of `i`). For the cochain complex of an increasing filtration
`G`, `D(p, q)` is the cohomology of the stage `G_{q+1}` and `E(p, q)` that of `G_{q+1} / G_q`.

The construction is functorial in morphisms of spectral objects
(`SpectralObject.exactCoupleFunctor`). The differential `d = j ∘ k : E(p, q) ⟶ E(p + 2, q - 1)` of
the couple is the connecting morphism `δ : H^{p+q}(q ≤ q + 1) ⟶ H^{p+q+1}(q - 1 ≤ q)`
(`SpectralObject.exactCouple_d`). Hence the complex `(E, j ∘ k)`, the first page of the spectral
sequence of the couple, is the second page of Mathlib's `E₂` spectral sequence
`X.spectralSequence coreE₂Cohomological`: the objects are identified by
`SpectralObject.exactCoupleEIso`, compatibly with the differentials
(`SpectralObject.exactCoupleEIso_hom_comp_d`), so that the two pages are isomorphic as complexes
(`SpectralObject.spectralSequencePageTwoIsoExactCouplePageOne`), naturally in `X`. In general the
differential on page `r` of the couple has degree `(2, -1) - (r - 1)(-1, 1) = (r + 1, -r)`, which is
the degree of the differential on page `r + 1` of Mathlib's spectral sequence.

## Main declarations

* `CategoryTheory.Abelian.SpectralObject.exactCouple`: the exact couple of `X`.
* `CategoryTheory.Abelian.SpectralObject.exactCoupleMap`,
  `CategoryTheory.Abelian.SpectralObject.exactCoupleFunctor`: its functoriality.
* `CategoryTheory.Abelian.SpectralObject.exactCouple_d`: the differential `j ∘ k` is `δ`.
* `CategoryTheory.Abelian.SpectralObject.exactCoupleEIso`,
  `CategoryTheory.Abelian.SpectralObject.exactCoupleEIso_hom_comp_d`: the first page of the couple
  is the second page of the `E₂` spectral sequence of `X`.
* `CategoryTheory.Abelian.SpectralObject.spectralSequencePageTwoIsoExactCouplePageOne`: this
  identification as an isomorphism of complexes, natural in `X` by
  `spectralSequencePageMap_comp_spectralSequencePageTwoIsoExactCouplePageOne_hom`.

## References

* C. A. Weibel, *An introduction to homological algebra*, §5.9 (the exact couple of a filtered
  complex, 5.9.4 and the discussion after it).
* J. M. Boardman, *Conditionally convergent spectral sequences*, Contemp. Math. 239 (1999), §0.
* The Stacks Project, *Homological Algebra*, §§21 and 23 (tags 011Q and 012B).
-/

public section

noncomputable section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] (X Y Z : SpectralObject C EInt)

section Aux

/-! ### Transport along equalities of degrees

The objects of the couple at two indices related by a degree live in cohomological degrees, and at
endpoints, which are only propositionally equal, so its maps end with an `eqToHom`. The lemmas of
this section treat all degrees and endpoints as variables, so that these equalities can be
substituted, and then apply the long exact sequences of the spectral object. -/

variable {X}

/-- Exactness at the target of `i`: `H^n(⊥ ≤ a) ⟶ H^n(⊥ ≤ b) ⟶ H^n(a ≤ b)`. -/
private lemma exact_ij_aux {n n' n'' : ℤ} (hn : n = n') (hn' : n' = n'') {a b c c' d' : EInt}
    (hcb : c ≤ b) (hc'd' : c' ≤ d') (hca : c = a) (hc' : c' = c) (hd' : d' = b)
    (φ : mk₁ (homOfLE (bot_le : ⊥ ≤ a)) ⟶ mk₁ (homOfLE (bot_le : ⊥ ≤ b)))
    (ψ : mk₁ (homOfLE (bot_le : ⊥ ≤ b)) ⟶ mk₁ (homOfLE hcb)) :
    ((X.H n).map φ ≫
        eqToHom (congrArg (fun m ↦ (X.H m).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ b)))) hn)) ≫
      ((X.H n').map ψ ≫ eqToHom (congrArg₂ (fun m (A : ComposableArrows EInt 1) ↦ (X.H m).obj A)
        hn' (ext₁ hc'.symm hd'.symm (Subsingleton.elim _ _) :
          mk₁ (homOfLE hcb) = mk₁ (homOfLE hc'd')))) = 0 ∧
    ∀ w, (ShortComplex.mk ((X.H n).map φ ≫
        eqToHom (congrArg (fun m ↦ (X.H m).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ b)))) hn))
      ((X.H n').map ψ ≫ eqToHom (congrArg₂ (fun m (A : ComposableArrows EInt 1) ↦ (X.H m).obj A)
        hn' (ext₁ hc'.symm hd'.symm (Subsingleton.elim _ _) :
          mk₁ (homOfLE hcb) = mk₁ (homOfLE hc'd')))) w).Exact := by
  subst hn hn' hc' hd' hca
  obtain rfl : φ = twoδ₂Toδ₁ (homOfLE (bot_le : ⊥ ≤ c')) (homOfLE hcb) (homOfLE bot_le)
      (Subsingleton.elim _ _) :=
    hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  obtain rfl : ψ = twoδ₁Toδ₀ (homOfLE bot_le) (homOfLE hcb) (homOfLE bot_le)
      (Subsingleton.elim _ _) :=
    hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp only [eqToHom_refl, Category.comp_id]
  exact ⟨X.zero₂ _ _ _ _ n, fun _ ↦ X.exact₂ _ _ _ _ n⟩

/-- Exactness at `E`: `H^n(⊥ ≤ b) ⟶ H^n(c ≤ b) ⟶ H^{n+1}(⊥ ≤ c)`. -/
private lemma exact_jk_aux {n n' n'' : ℤ} (hn : n = n') (hn' : n' + 1 = n'') {b c c' d' e : EInt}
    (hcb : c ≤ b) (hc'd' : c' ≤ d') (hc' : c' = c) (hd' : d' = b) (he : e = c')
    (ψ : mk₁ (homOfLE (bot_le : ⊥ ≤ b)) ⟶ mk₁ (homOfLE hcb)) :
    ((X.H n).map ψ ≫ eqToHom (congrArg₂ (fun m (A : ComposableArrows EInt 1) ↦ (X.H m).obj A)
        hn (ext₁ hc'.symm hd'.symm (Subsingleton.elim _ _) :
          mk₁ (homOfLE hcb) = mk₁ (homOfLE hc'd')))) ≫
      (X.δ (homOfLE (bot_le : ⊥ ≤ c')) (homOfLE hc'd') n' n'' hn' ≫
        eqToHom (congrArg (fun x : EInt ↦ (X.H n'').obj (mk₁ (homOfLE (bot_le : ⊥ ≤ x))))
          he.symm)) = 0 ∧
    ∀ w, (ShortComplex.mk
      ((X.H n).map ψ ≫ eqToHom (congrArg₂ (fun m (A : ComposableArrows EInt 1) ↦ (X.H m).obj A)
        hn (ext₁ hc'.symm hd'.symm (Subsingleton.elim _ _) :
          mk₁ (homOfLE hcb) = mk₁ (homOfLE hc'd'))))
      (X.δ (homOfLE (bot_le : ⊥ ≤ c')) (homOfLE hc'd') n' n'' hn' ≫
        eqToHom (congrArg (fun x : EInt ↦ (X.H n'').obj (mk₁ (homOfLE (bot_le : ⊥ ≤ x))))
          he.symm)) w).Exact := by
  subst hn hc' hd' he
  obtain rfl : ψ = twoδ₁Toδ₀ (homOfLE bot_le) (homOfLE hcb) (homOfLE bot_le)
      (Subsingleton.elim _ _) :=
    hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp only [eqToHom_refl, Category.comp_id]
  exact ⟨X.zero₃ _ _ _ _ n n'' hn', fun _ ↦ X.exact₃ _ _ _ _ n n'' hn'⟩

/-- Exactness at the target of `k`: `H^n(c ≤ d) ⟶ H^{n+1}(⊥ ≤ c) ⟶ H^{n+1}(⊥ ≤ d)`. -/
private lemma exact_ki_aux {n n' n'' : ℤ} (hn : n + 1 = n') (hn' : n' = n'') {c d e f : EInt}
    (hcd : c ≤ d) (he : e = c) (hf : f = d)
    (φ : mk₁ (homOfLE (bot_le : ⊥ ≤ e)) ⟶ mk₁ (homOfLE (bot_le : ⊥ ≤ f))) :
    (X.δ (homOfLE (bot_le : ⊥ ≤ c)) (homOfLE hcd) n n' hn ≫
        eqToHom (congrArg (fun x : EInt ↦ (X.H n').obj (mk₁ (homOfLE (bot_le : ⊥ ≤ x))))
          he.symm)) ≫
      ((X.H n').map φ ≫
        eqToHom (congrArg (fun m ↦ (X.H m).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ f)))) hn')) = 0 ∧
    ∀ w, (ShortComplex.mk
      (X.δ (homOfLE (bot_le : ⊥ ≤ c)) (homOfLE hcd) n n' hn ≫
        eqToHom (congrArg (fun x : EInt ↦ (X.H n').obj (mk₁ (homOfLE (bot_le : ⊥ ≤ x))))
          he.symm))
      ((X.H n').map φ ≫
        eqToHom (congrArg (fun m ↦ (X.H m).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ f)))) hn'))
        w).Exact := by
  subst hn' he hf
  obtain rfl : φ = twoδ₂Toδ₁ (homOfLE (bot_le : ⊥ ≤ e)) (homOfLE hcd) (homOfLE bot_le)
      (Subsingleton.elim _ _) :=
    hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp only [eqToHom_refl, Category.comp_id]
  exact ⟨X.zero₁ _ _ _ _ n n' hn, fun _ ↦ X.exact₁ _ _ _ _ n n' hn⟩

/-- The composite `j ∘ k` through `H^{n+1}(⊥ ≤ a)` is the connecting morphism of `c ≤ a ≤ b`. -/
private lemma δ_comp_eqToHom_comp_map_comp_eqToHom {n n' n'' : ℤ} (hn : n + 1 = n')
    (hn'' : n + 1 = n'') {a b a' c c' b' b'' : EInt} (hab : a ≤ b)
    (hca' : c ≤ a') (hc'b' : c' ≤ b') (hb'b'' : b' ≤ b'') (ha' : a' = a) (hc' : c' = c)
    (hb' : b' = a) (hb'' : b'' = b)
    (ψ : mk₁ (homOfLE (bot_le : ⊥ ≤ a')) ⟶ mk₁ (homOfLE hca')) :
    (X.δ (homOfLE (bot_le : ⊥ ≤ a)) (homOfLE hab) n n' hn ≫ eqToHom (by subst ha'; rfl)) ≫
        ((X.H n').map ψ ≫
          eqToHom (by obtain rfl : n' = n'' := hn.symm.trans hn''; subst ha' hc' hb'; rfl)) =
      eqToHom (by subst hb' hb''; rfl) ≫ X.δ (homOfLE hc'b') (homOfLE hb'b'') n n'' hn'' := by
  obtain rfl : n' = n'' := hn.symm.trans hn''
  subst ha' hc' hb' hb''
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  simpa using (X.δ_naturality (homOfLE bot_le) (homOfLE hab) (homOfLE hc'b') (homOfLE hab) ψ
    (𝟙 _) n n' (Subsingleton.elim _ _) hn).symm

end Aux

/-- The exact couple of a spectral object `X` indexed by `EInt`: `D(p, q) = H^{p+q}(⊥ ≤ q + 1)`,
`E(p, q) = H^{p+q}(q ≤ q + 1)`, with `i` induced by `q + 1 ≤ q + 2`, `j` induced by
`(⊥ ≤ q + 1) ⟶ (q ≤ q + 1)` and `k` the connecting morphism
`δ : H^{p+q}(q ≤ q + 1) ⟶ H^{p+q+1}(⊥ ≤ q)`, of degrees `(-1, 1)`, `(0, 0)` and `(2, -1)`. -/
@[expose]
def exactCouple : TauCeti.ExactCouple C ((-1, 1) : ℤ × ℤ) (0, 0) (2, -1) where
  D pq := (X.H (pq.1 + pq.2)).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ ((pq.2 + 1 : ℤ) : EInt))))
  E pq := (X.H (pq.1 + pq.2)).obj
    (mk₁ (homOfLE (by simp : ((pq.2 : ℤ) : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt))))
  i x y h := (X.H (x.1 + x.2)).map
      (twoδ₂Toδ₁ (homOfLE (bot_le : ⊥ ≤ ((x.2 + 1 : ℤ) : EInt)))
        (homOfLE (by subst h; simp : ((x.2 + 1 : ℤ) : EInt) ≤ ((y.2 + 1 : ℤ) : EInt)))
        (homOfLE (bot_le : ⊥ ≤ ((y.2 + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)) ≫
    eqToHom (congrArg (fun n ↦ (X.H n).obj _) (by subst h; dsimp; lia))
  j x y h := (X.H (x.1 + x.2)).map
      (twoδ₁Toδ₀ (homOfLE (bot_le : ⊥ ≤ ((x.2 : ℤ) : EInt)))
        (homOfLE (by simp : ((x.2 : ℤ) : EInt) ≤ ((x.2 + 1 : ℤ) : EInt)))
        (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
    eqToHom (congrArg₂ (fun (n q : ℤ) ↦ (X.H n).obj
      (mk₁ (homOfLE (by simp : ((q : ℤ) : EInt) ≤ ((q + 1 : ℤ) : EInt)))))
      (by subst h; dsimp; lia) (by subst h; dsimp; lia))
  k x y h := X.δ (homOfLE (bot_le : ⊥ ≤ ((x.2 : ℤ) : EInt)))
      (homOfLE (by simp : ((x.2 : ℤ) : EInt) ≤ ((x.2 + 1 : ℤ) : EInt)))
      (x.1 + x.2) (y.1 + y.2) (by subst h; dsimp; lia) ≫
    eqToHom (congrArg (fun q : ℤ ↦ (X.H (y.1 + y.2)).obj
      (mk₁ (homOfLE (bot_le : ⊥ ≤ (q : EInt))))) (by subst h; dsimp; lia))
  i_comp_j x y z hxy hyz := by
    exact (exact_ij_aux (by subst hxy; dsimp; lia) (by subst hyz; dsimp; lia)
      _ _ (by subst_vars; simp) (by subst_vars; simp)
      (by subst_vars; simp) _ _).1
  j_comp_k x y z hxy hyz := by
    exact (exact_jk_aux (by subst hxy; dsimp; lia) (by subst hyz; dsimp; lia)
      _ _ (by subst_vars; simp) (by subst_vars; simp)
      (by subst_vars; simp) _).1
  k_comp_i x y z hxy hyz := by
    exact (exact_ki_aux _ (by subst hyz; dsimp; lia) _
      (by subst_vars; simp) (by subst_vars; simp) _).1
  exact_ij x y z hxy hyz := by
    exact (exact_ij_aux (by subst hxy; dsimp; lia) (by subst hyz; dsimp; lia)
      _ _ (by subst_vars; simp) (by subst_vars; simp)
      (by subst_vars; simp) _ _).2 _
  exact_jk x y z hxy hyz := by
    exact (exact_jk_aux (by subst hxy; dsimp; lia) (by subst hyz; dsimp; lia)
      _ _ (by subst_vars; simp) (by subst_vars; simp)
      (by subst_vars; simp) _).2 _
  exact_ki x y z hxy hyz := by
    exact (exact_ki_aux _ (by subst hyz; dsimp; lia) _
      (by subst_vars; simp) (by subst_vars; simp) _).2 _

@[simp]
lemma exactCouple_D (pq : ℤ × ℤ) :
    X.exactCouple.D pq =
      (X.H (pq.1 + pq.2)).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ ((pq.2 + 1 : ℤ) : EInt)))) :=
  (rfl)

@[simp]
lemma exactCouple_E (pq : ℤ × ℤ) :
    X.exactCouple.E pq = (X.H (pq.1 + pq.2)).obj
      (mk₁ (homOfLE (by simp : ((pq.2 : ℤ) : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))) :=
  (rfl)

/-- The map `i : H^{p+q}(⊥ ≤ q + 1) ⟶ H^{p+q}(⊥ ≤ q + 2)` of the exact couple. -/
lemma exactCouple_i ⦃x y : ℤ × ℤ⦄ (h : x + (-1, 1) = y) :
    X.exactCouple.i h = (X.H (x.1 + x.2)).map
      (twoδ₂Toδ₁ (homOfLE (bot_le : ⊥ ≤ ((x.2 + 1 : ℤ) : EInt)))
        (homOfLE (by subst h; simp : ((x.2 + 1 : ℤ) : EInt) ≤ ((y.2 + 1 : ℤ) : EInt)))
        (homOfLE (bot_le : ⊥ ≤ ((y.2 + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)) ≫
      eqToHom (congrArg (fun n ↦ (X.H n).obj _) (by subst h; dsimp; lia)) :=
  (rfl)

/-- The map `j : H^{p+q}(⊥ ≤ q + 1) ⟶ H^{p+q}(q ≤ q + 1)` of the exact couple. -/
lemma exactCouple_j ⦃x y : ℤ × ℤ⦄ (h : x + (0, 0) = y) :
    X.exactCouple.j h = (X.H (x.1 + x.2)).map
      (twoδ₁Toδ₀ (homOfLE (bot_le : ⊥ ≤ ((x.2 : ℤ) : EInt)))
        (homOfLE (by simp : ((x.2 : ℤ) : EInt) ≤ ((x.2 + 1 : ℤ) : EInt)))
        (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
      eqToHom (congrArg₂ (fun (n q : ℤ) ↦ (X.H n).obj
        (mk₁ (homOfLE (by simp : ((q : ℤ) : EInt) ≤ ((q + 1 : ℤ) : EInt)))))
        (by subst h; dsimp; lia) (by subst h; dsimp; lia)) :=
  (rfl)

/-- The map `k : H^{p+q}(q ≤ q + 1) ⟶ H^{p+q+1}(⊥ ≤ q)` of the exact couple is the connecting
morphism of the spectral object. -/
lemma exactCouple_k ⦃x y : ℤ × ℤ⦄ (h : x + (2, -1) = y) :
    X.exactCouple.k h = X.δ (homOfLE (bot_le : ⊥ ≤ ((x.2 : ℤ) : EInt)))
      (homOfLE (by simp : ((x.2 : ℤ) : EInt) ≤ ((x.2 + 1 : ℤ) : EInt)))
      (x.1 + x.2) (y.1 + y.2) (by subst h; dsimp; lia) ≫
      eqToHom (congrArg (fun q : ℤ ↦ (X.H (y.1 + y.2)).obj
        (mk₁ (homOfLE (bot_le : ⊥ ≤ (q : EInt))))) (by subst h; dsimp; lia)) :=
  (rfl)

section Functoriality

variable {X Y Z}

/-- A morphism of spectral objects commutes with a map `(X.H n).map f` followed by the
transport along an equality of degrees and arrows. -/
private lemma app_comp_map_comp_eqToHom (φ : X ⟶ Y) {n n' : ℤ} (hn : n = n')
    {A B B' : ComposableArrows EInt 1} (hB : B = B') (f : A ⟶ B) :
    (φ.hom n).app A ≫ (Y.H n).map f ≫ eqToHom (by rw [hn, hB]) =
      ((X.H n).map f ≫ eqToHom (by rw [hn, hB])) ≫ (φ.hom n').app B' := by
  subst hn hB
  simp

/-- A morphism of spectral objects commutes with a connecting morphism followed by a transport
along an equality of arrows. -/
private lemma app_comp_δ_comp_eqToHom (φ : X ⟶ Y) {n n' : ℤ} (hn : n + 1 = n')
    {a b c : EInt} (f : a ⟶ b) (g : b ⟶ c) {B' : ComposableArrows EInt 1} (hB : mk₁ f = B') :
    (φ.hom n).app (mk₁ g) ≫ Y.δ f g n n' hn ≫ eqToHom (by rw [hB]) =
      (X.δ f g n n' hn ≫ eqToHom (by rw [hB])) ≫ (φ.hom n').app B' := by
  subst hB
  simp

/-- The morphism of exact couples induced by a morphism of spectral objects: on `D(p, q)` and on
`E(p, q)` it is the component of `φ` in degree `p + q`. -/
def exactCoupleMap (φ : X ⟶ Y) : X.exactCouple ⟶ Y.exactCouple where
  homD x := (φ.hom (x.1 + x.2)).app _
  homE x := (φ.hom (x.1 + x.2)).app _
  comm_i x y h := by
    exact app_comp_map_comp_eqToHom φ (by subst h; dsimp; lia) rfl _
  comm_j x y h := by
    exact app_comp_map_comp_eqToHom φ (by subst h; dsimp; lia)
      (ext₁ (by subst h; simp) (by subst h; simp) (Subsingleton.elim _ _)) _
  comm_k x y h := by
    exact app_comp_δ_comp_eqToHom φ _ (homOfLE _) (homOfLE _)
      (ext₁ (by rfl) (by subst h; simp) (Subsingleton.elim _ _))

@[simp]
lemma exactCoupleMap_homD (φ : X ⟶ Y) (x : ℤ × ℤ) :
    (exactCoupleMap φ).homD x = (φ.hom (x.1 + x.2)).app _ :=
  (rfl)

@[simp]
lemma exactCoupleMap_homE (φ : X ⟶ Y) (x : ℤ × ℤ) :
    (exactCoupleMap φ).homE x = (φ.hom (x.1 + x.2)).app _ :=
  (rfl)

@[simp]
lemma exactCoupleMap_id : exactCoupleMap (𝟙 X) = 𝟙 X.exactCouple := by
  ext <;> rfl

@[reassoc, simp]
lemma exactCoupleMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    exactCoupleMap (φ ≫ ψ) = exactCoupleMap φ ≫ exactCoupleMap ψ := by
  ext <;> rfl

variable (C) in
/-- The exact couple of a spectral object indexed by `EInt`, as a functor. -/
@[expose, simps]
def exactCoupleFunctor :
    SpectralObject C EInt ⥤ TauCeti.ExactCouple C ((-1, 1) : ℤ × ℤ) (0, 0) (2, -1) where
  obj X := X.exactCouple
  map φ := exactCoupleMap φ

end Functoriality

section Differential

/-- The differential `d = j ∘ k : E(p, q) ⟶ E(p + 2, q - 1)` of the exact couple of `X` is the
connecting morphism `δ : H^{p+q}(q ≤ q + 1) ⟶ H^{p+q+1}(q - 1 ≤ q)` of the spectral object. -/
theorem exactCouple_d ⦃x y : ℤ × ℤ⦄ (h : x + (2, -1) + (0, 0) = y) :
    X.exactCouple.d h =
      eqToHom (congrArg (fun q : ℤ ↦ (X.H (x.1 + x.2)).obj
          (mk₁ (homOfLE (by simp : ((q : ℤ) : EInt) ≤ ((q + 1 : ℤ) : EInt)))))
          (by subst h; dsimp; lia : x.2 = y.2 + 1)) ≫
        X.δ (homOfLE (by simp : ((y.2 : ℤ) : EInt) ≤ ((y.2 + 1 : ℤ) : EInt)))
          (homOfLE (by simp : ((y.2 + 1 : ℤ) : EInt) ≤ ((y.2 + 1 + 1 : ℤ) : EInt)))
          (x.1 + x.2) (y.1 + y.2) (by subst h; dsimp; lia) := by
  rw [X.exactCouple.d_eq h rfl h, exactCouple_k, exactCouple_j]
  exact δ_comp_eqToHom_comp_map_comp_eqToHom _ _ _ _ _ _
    (by simp) (by subst h; simp) (by subst h; simp) (by subst h; simp) _

/-- The object `E(p, q) = H^{p+q}(q ≤ q + 1)` of the exact couple of `X` is the object at `(p, q)`
on the second page of the `E₂` spectral sequence of `X`. -/
def exactCoupleEIso (pq : ℤ × ℤ) :
    X.exactCouple.E pq ≅ ((X.spectralSequence coreE₂Cohomological).page 2).X pq :=
  (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq ((pq.2 : ℤ) : EInt)
    ((pq.2 + 1 : ℤ) : EInt) rfl rfl (pq.1 + pq.2) rfl).symm

@[simp]
lemma exactCoupleEIso_hom (pq : ℤ × ℤ) :
    (X.exactCoupleEIso pq).hom = (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq
      ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) rfl rfl (pq.1 + pq.2) rfl).inv :=
  (rfl)

@[simp]
lemma exactCoupleEIso_inv (pq : ℤ × ℤ) :
    (X.exactCoupleEIso pq).inv = (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq
      ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) rfl rfl (pq.1 + pq.2) rfl).hom :=
  (rfl)

/-- Through `exactCoupleEIso`, the differential `d = j ∘ k` of the exact couple of `X` is the
differential of the second page of the `E₂` spectral sequence of `X`. -/
@[reassoc]
theorem exactCoupleEIso_hom_comp_d ⦃pq pq' : ℤ × ℤ⦄ (h : pq + (2, -1) + (0, 0) = pq') :
    (X.exactCoupleEIso pq).hom ≫ ((X.spectralSequence coreE₂Cohomological).page 2).d pq pq' =
      X.exactCouple.d h ≫ (X.exactCoupleEIso pq').hom := by
  have hpq : (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).Rel pq pq' := by
    subst h
    simp [ComplexShape.up'_Rel]
  rw [X.spectralSequence_first_page_d_eq coreE₂Cohomological pq pq' hpq
      ((pq'.2 : ℤ) : EInt) ((pq'.2 + 1 : ℤ) : EInt) ((pq'.2 + 1 + 1 : ℤ) : EInt) rfl
      (by subst h; simp) (by subst h; simp) (pq.1 + pq.2) (pq'.1 + pq'.2) rfl
      (by subst h; dsimp; lia),
    X.spectralSequenceFirstPageXIso_hom_congr coreE₂Cohomological pq _ _
      (i₁' := ((pq.2 : ℤ) : EInt)) (i₂' := ((pq.2 + 1 : ℤ) : EInt)) rfl rfl,
    exactCouple_d]
  simp only [exactCoupleEIso_hom, Category.assoc]
  -- The two isomorphisms agree, but one composite passes through `X.exactCouple.E pq` and the
  -- other through its definition `H^{p+q}(q ≤ q + 1)`, which `rw` does not unfold.
  erw [Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm

end Differential

section PageComparison

/-- The identification of `E(p, q)` with the object at `(p, q)` on the second page of the `E₂`
spectral sequence is natural in the spectral object. -/
@[reassoc]
lemma spectralSequencePageXMap_comp_exactCoupleEIso_inv {X Y : SpectralObject C EInt} (φ : X ⟶ Y)
    (pq : ℤ × ℤ) :
    spectralSequencePageXMap coreE₂Cohomological φ 2 le_rfl pq ≫ (Y.exactCoupleEIso pq).inv =
      (X.exactCoupleEIso pq).inv ≫ (exactCoupleMap φ).homE pq := by
  rw [exactCoupleEIso_inv, exactCoupleEIso_inv, exactCoupleMap_homE]
  exact spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom
    coreE₂Cohomological φ pq _ _ rfl rfl _ rfl

/-- The second page of the `E₂` spectral sequence of `X` is isomorphic, as a complex, to the first
page of the spectral sequence of the exact couple of `X`. -/
def spectralSequencePageTwoIsoExactCouplePageOne :
    (X.spectralSequence coreE₂Cohomological).page 2 ≅ X.exactCouple.spectralSequence.page 1 :=
  HomologicalComplex.Hom.isoOfComponents (fun pq ↦ (X.exactCoupleEIso pq).symm)
    (fun x y h ↦ by
      have hxy : x + ((2, -1) : ℤ × ℤ) + (0, 0) = y := (add_zero _).trans h
      rw [X.exactCouple.spectralSequence_page_one_d hxy]
      exact (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
        (X.exactCoupleEIso_hom_comp_d hxy).symm |>.trans (Category.assoc _ _ _)))

/-- The components of the page comparison are the inverses of the identifications
`exactCoupleEIso`. -/
@[simp]
lemma spectralSequencePageTwoIsoExactCouplePageOne_hom_f (pq : ℤ × ℤ) :
    X.spectralSequencePageTwoIsoExactCouplePageOne.hom.f pq = (X.exactCoupleEIso pq).inv :=
  (rfl)

/-- The components of the inverse page comparison are the identifications `exactCoupleEIso`. -/
@[simp]
lemma spectralSequencePageTwoIsoExactCouplePageOne_inv_f (pq : ℤ × ℤ) :
    X.spectralSequencePageTwoIsoExactCouplePageOne.inv.f pq = (X.exactCoupleEIso pq).hom :=
  (rfl)

/-- The comparison of the second page of the `E₂` spectral sequence with the first page of the
exact couple commutes with the maps induced by a morphism of spectral objects. -/
@[reassoc]
lemma spectralSequencePageMap_comp_spectralSequencePageTwoIsoExactCouplePageOne_hom
    {X Y : SpectralObject C EInt} (φ : X ⟶ Y) :
    spectralSequencePageMap coreE₂Cohomological φ 2 le_rfl ≫
        Y.spectralSequencePageTwoIsoExactCouplePageOne.hom =
      X.spectralSequencePageTwoIsoExactCouplePageOne.hom ≫
        (TauCeti.ExactCouple.spectralSequenceMap (exactCoupleMap φ)).hom 1 := by
  ext pq
  simpa only [HomologicalComplex.comp_f, spectralSequencePageMap_f,
    spectralSequencePageTwoIsoExactCouplePageOne_hom_f,
    TauCeti.ExactCouple.spectralSequence_page_one_X,
    TauCeti.ExactCouple.spectralSequenceMap_hom_one_f] using
    spectralSequencePageXMap_comp_exactCoupleEIso_inv φ pq

end PageComparison

end CategoryTheory.Abelian.SpectralObject
